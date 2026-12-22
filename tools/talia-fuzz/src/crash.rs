use crate::generated::fuzz::{pipeline, pipeline_files_with};

const STACK_BYTES: usize = 256 << 20;

const INPUT_SECONDS: u64 = 8;

fn on_big_stack(run: impl FnOnce() -> Result<(), String> + Send + 'static) {
    let (done, verdict) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(move || {
            let _ = done.send(run());
        })
        .expect("spawn the pipeline thread");
    match verdict.recv_timeout(std::time::Duration::from_secs(INPUT_SECONDS)) {
        Ok(Ok(())) => {}
        Ok(Err(signature)) => panic!("{signature}"),
        Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => panic!("panic outside a stage"),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            eprintln!("the front end is not over after {INPUT_SECONDS} s on one input");
            std::process::abort();
        }
    }
}

pub fn front_end_ends_within(files: Vec<(String, String)>, limit: std::time::Duration) -> bool {
    let (done, verdict) = std::sync::mpsc::channel();
    std::thread::Builder::new()
        .stack_size(STACK_BYTES)
        .spawn(move || {
            let _ = pipeline_files_with(&files, false);
            let _ = done.send(());
        })
        .expect("spawn the pipeline thread");
    verdict.recv_timeout(limit).is_ok()
}

pub fn check_files(files: Vec<(String, String)>, apalache: bool) {
    on_big_stack(move || pipeline_files_with(&files, apalache));
}

pub fn check_text(bytes: &[u8]) {
    if let Ok(text) = std::str::from_utf8(bytes) {
        let text = text.to_string();
        on_big_stack(move || pipeline(&text));
    }
}

#[cfg(test)]
mod tests {
    use crate::spec::ModelSpec;

    #[test]
    fn crash_spec() {
        bolero::check!()
            .with_arbitrary::<ModelSpec>()
            .for_each(|spec| super::check_files(spec.files(), false));
    }

    #[test]
    fn crash_spec_apalache() {
        bolero::check!()
            .with_arbitrary::<ModelSpec>()
            .for_each(|spec| super::check_files(spec.files(), true));
    }

    #[test]
    fn crash_text() {
        bolero::check!().for_each(|bytes: &[u8]| super::check_text(bytes));
    }
}
