use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::Instant,
};

use bolero_engine::driver;

use crate::{
    diff::{Batch, Options, Scope, evaluate, keys},
    oracle::{Class, Finding},
    rewrites,
    spec::{ModelSpec, seeded_family_bytes},
};

pub struct Cluster {
    pub class: Class,
    pub cause: String,
    pub seeds: Vec<u64>,
    pub runs: BTreeSet<String>,
    pub first: Finding,
    pub dir: Option<PathBuf>,
    pub note: String,
}

pub fn clusters(batch: &Batch) -> Vec<Cluster> {
    let mut map: BTreeMap<(Class, String), Cluster> = BTreeMap::new();
    for result in &batch.results {
        for finding in &result.findings {
            let cluster = map
                .entry((finding.class, finding.cause.clone()))
                .or_insert_with(|| Cluster {
                    class: finding.class,
                    cause: finding.cause.clone(),
                    seeds: Vec::new(),
                    runs: BTreeSet::new(),
                    first: finding.clone(),
                    dir: None,
                    note: String::new(),
                });
            if !cluster.seeds.contains(&result.seed) {
                cluster.seeds.push(result.seed);
            }
            cluster.runs.insert(finding.run.clone());
        }
    }
    map.into_values().collect()
}

fn slug(text: &str) -> String {
    let mut out = String::new();
    for c in text.chars() {
        if c.is_ascii_alphanumeric() {
            out.push(c.to_ascii_lowercase());
        } else if !out.ends_with('-') {
            out.push('-');
        }
        if out.len() >= 48 {
            break;
        }
    }
    out.trim_matches('-').to_string()
}

fn confirm_rewrite(options: &Options, cluster: &mut Cluster, index: usize) {
    let seed = cluster.seeds[0];
    let end = options.limits.deadline.unwrap_or(options.deadline);
    if Instant::now() >= end {
        cluster.note = "no second look: the deadline of the command".into();
        return;
    }
    let scope = Scope::Only(cluster.first.run.clone());
    let work = options.out.join(format!("work/shrink{index}"));
    let again = rewrites::evaluate(options, seed, &work, &scope);
    let _ = fs::remove_dir_all(&work);
    let seen = keys(&again).contains(&(cluster.class, cluster.cause.clone()));
    cluster.note = match (seen, again.cut) {
        (true, _) => "seen again; not shrunk: the rewrites have no shrinker here".into(),
        (false, true) => "second look cut by the deadline of the command".into(),
        (false, false) => "not seen on a second run of the same model".into(),
    };
    let dir = options.out.join(format!(
        "clusters/{index:02}-{}-{}",
        cluster.class.slug(),
        slug(&cluster.cause)
    ));
    for form in rewrites::forms_of(seed) {
        if form.name != "base" && form.run != cluster.first.run {
            continue;
        }
        let folder = dir.join(form.name.replace('+', "_"));
        fs::create_dir_all(&folder).expect("create cluster folder");
        for (path, text) in &form.files {
            fs::write(folder.join(path), text).expect("write model file");
        }
    }
    let text = format!(
        "class: {}\ncause: {}\nmodels: {} (seeds {:?})\nruns: {:?}\nnote: {}\nfirst seed: {seed}\n\ncommands:\n{}\n\ndetail:\n{}\n",
        cluster.class.label(),
        cluster.cause,
        cluster.seeds.len(),
        cluster.seeds.iter().take(20).collect::<Vec<_>>(),
        cluster.runs,
        cluster.note,
        again.commands.join("\n"),
        cluster.first.detail,
    );
    fs::write(dir.join("finding.txt"), text).expect("write finding.txt");
    cluster.dir = Some(dir);
}

fn confirm_and_shrink(options: &Options, cluster: &mut Cluster, index: usize, shrink: bool) {
    if options.rewrites {
        return confirm_rewrite(options, cluster, index);
    }
    let seed = cluster.seeds[0];
    let key = (cluster.class, cluster.cause.clone());
    let scope = Scope::Only(cluster.first.run.clone());
    let work = options.out.join(format!("work/shrink{index}"));
    let mut bytes = seeded_family_bytes(seed, options.family);
    bytes.truncate(ModelSpec::read(&bytes).1);
    let memo: Mutex<BTreeMap<Vec<(String, String)>, bool>> = Mutex::new(BTreeMap::new());
    let runs = AtomicUsize::new(0);
    let shows = |input: &[u8]| {
        let spec = ModelSpec::from_bytes(input);
        let files = spec.files();
        if let Some(known) = memo.lock().unwrap().get(&files) {
            return *known;
        }
        runs.fetch_add(1, Ordering::SeqCst);
        let result = evaluate(options, &spec, seed, &work, &scope);
        if result.cut {
            return false;
        }
        let shown = keys(&result).contains(&key);
        memo.lock().unwrap().insert(files, shown);
        shown
    };
    let over = || {
        let end = options.limits.deadline.unwrap_or(options.deadline);
        Instant::now() >= end
    };
    if over() {
        cluster.note = "no second look: the deadline of the command".into();
        return;
    }
    let seen = shows(&bytes);
    if !seen && over() {
        cluster.note = "second look cut by the deadline of the command".into();
        return;
    } else if !seen {
        cluster.note = "not seen on a second run of the same model".into();
    } else if shrink {
        let started = Instant::now();
        let best = Mutex::new(bytes.clone());
        let mut test = |input: &[u8]| {
            if started.elapsed() > options.shrink * 2 || over() {
                return true;
            }
            let shown = shows(input);
            if shown {
                *best.lock().unwrap() = input.to_vec();
            }
            !shown
        };
        let settings = driver::Options::default().with_shrink_time(options.shrink);
        let _ = bolero_engine::shrink::shrink(&mut test, bytes.clone(), None, &settings);
        bytes = best.into_inner().unwrap();
        cluster.note = format!("seen again; shrunk in {} runs", runs.load(Ordering::SeqCst));
    } else {
        cluster.note = "seen again alone; not shrunk".into();
    }
    let spec = ModelSpec::from_bytes(&bytes);
    let last = evaluate(options, &spec, seed, &work, &scope);
    let dir = options.out.join(format!(
        "clusters/{index:02}-{}-{}",
        cluster.class.slug(),
        slug(&cluster.cause)
    ));
    fs::create_dir_all(&dir).expect("create cluster folder");
    for (path, text) in spec.files() {
        fs::write(dir.join(path), text).expect("write model file");
    }
    if let Some((name, files)) = crate::spec_forms::form_files(&spec, &cluster.first.run) {
        crate::run::write_model(
            &dir.join(format!("form-{}", name.replace('@', "_"))),
            &files,
        );
    }
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    let detail = last
        .findings
        .iter()
        .find(|f| (f.class, &f.cause) == (cluster.class, &cluster.cause))
        .map_or(cluster.first.detail.clone(), |f| f.detail.clone());
    let text = format!(
        "class: {}\ncause: {}\nmodels: {} (seeds {:?})\nruns: {:?}\nnote: {}\nfirst seed: {seed}\ninput: {hex}\n\ncommands (in this folder):\n{}\n\ndetail:\n{detail}\n\nspec:\n{spec:#?}\n",
        cluster.class.label(),
        cluster.cause,
        cluster.seeds.len(),
        cluster.seeds.iter().take(20).collect::<Vec<_>>(),
        cluster.runs,
        cluster.note,
        last.commands.join("\n"),
    );
    fs::write(dir.join("finding.txt"), text).expect("write finding.txt");
    let _ = fs::remove_dir_all(&work);
    cluster.dir = Some(dir);
}

pub fn finish(options: &Options, clusters: &mut [Cluster]) {
    {
        let next = AtomicUsize::new(0);
        let slots: Vec<Mutex<&mut Cluster>> = clusters.iter_mut().map(Mutex::new).collect();
        std::thread::scope(|scope| {
            for _ in 0..options.jobs {
                scope.spawn(|| {
                    loop {
                        let index = next.fetch_add(1, Ordering::SeqCst);
                        let Some(slot) = slots.get(index) else {
                            break;
                        };
                        let mut cluster = slot.lock().unwrap();
                        let timing = cluster.class.needs_rerun_alone(&cluster.cause);
                        if cluster.dir.is_none()
                            && !timing
                            && cluster.class != Class::Documented
                            && options.confirm
                        {
                            confirm_and_shrink(options, &mut cluster, index, true);
                        }
                    }
                });
            }
        });
    }
    for (index, cluster) in clusters.iter_mut().enumerate() {
        if cluster.class.needs_rerun_alone(&cluster.cause)
            && options.confirm
            && cluster.dir.is_none()
        {
            confirm_and_shrink(options, cluster, index, false);
        }
    }
}
