use std::{cell::Cell, fs, path::Path};

thread_local! {
    static NEXT_CASE: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn keep(path: &Path) {
    let case = NEXT_CASE.with(|next| {
        let case = next.get() + 1;
        next.set(case);
        case
    });
    let Some(root) = std::env::var_os("TALIA_S23_KEEP_MODULES") else {
        return;
    };
    let thread = std::thread::current();
    let test = thread
        .name()
        .expect("inline modules are written by a named test");
    let target = Path::new(&root)
        .join(test)
        .join(format!("run-{}", std::process::id()))
        .join(format!("case-{case:03}"));
    fs::create_dir_all(&target).unwrap();
    for entry in fs::read_dir(path.parent().unwrap()).unwrap() {
        let source = entry.unwrap().path();
        if source
            .extension()
            .is_some_and(|extension| extension == "tla" || extension == "cfg")
        {
            fs::copy(&source, target.join(source.file_name().unwrap())).unwrap();
        }
    }
}

pub(super) fn current() -> Option<(String, usize)> {
    let case = NEXT_CASE.with(Cell::get);
    (case > 0).then(|| (std::thread::current().name().unwrap().to_owned(), case))
}
