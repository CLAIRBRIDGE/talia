use crate::{ast, check, modules, parser, view};
#[cfg(any(feature = "native", target_arch = "wasm32"))]
mod checking;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub use checking::{bound_json, check_json};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Deserialize)]
struct Source {
    name: String,
    text: String,
}

#[derive(Serialize)]
struct Diagnostic<'a> {
    stage: &'a str,
    message: String,
    source: Option<ast::Span>,
}

#[derive(Serialize)]
struct Diagnostics<'a> {
    format: &'static str,
    jobs: [(); 0],
    warnings: [(); 0],
    diagnostics: [Diagnostic<'a>; 1],
}

pub fn view_json(sources_json: &str, scenario: Option<String>) -> String {
    crate::stack::grow(move || view_json_inner(sources_json, scenario))
}

fn view_json_inner(sources_json: &str, scenario: Option<String>) -> String {
    match build_view(sources_json, scenario.as_deref()) {
        Ok(json) => json,
        Err(diagnostic) => serde_json::to_string(&Diagnostics {
            format: "talia-check-v1",
            jobs: [],
            warnings: [],
            diagnostics: [diagnostic],
        })
        .expect("diagnostics are JSON serializable"),
    }
}

pub fn view_project_json(files_json: &str, entry_path: &str, scenario: Option<String>) -> String {
    crate::stack::grow(move || view_project_json_inner(files_json, entry_path, scenario))
}

fn view_project_json_inner(files_json: &str, entry_path: &str, scenario: Option<String>) -> String {
    match build_project_view(files_json, entry_path, scenario.as_deref()) {
        Ok(json) => json,
        Err(diagnostic) => serde_json::to_string(&Diagnostics {
            format: "talia-check-v1",
            jobs: [],
            warnings: [],
            diagnostics: [diagnostic],
        })
        .expect("diagnostics are JSON serializable"),
    }
}

fn build_project_view<'a>(
    files_json: &str,
    entry_path: &str,
    scenario: Option<&str>,
) -> Result<String, Diagnostic<'a>> {
    let files: BTreeMap<String, String> = serde_json::from_str(files_json)
        .map_err(|error| diagnostic("input", error.to_string(), None))?;
    let provider =
        modules::FileMapProvider::new(files).map_err(|error| diagnostic("input", error, None))?;
    let project = modules::load(&provider, entry_path)
        .map_err(|error| diagnostic("resolve", error.message, Some(error.span)))?;
    let declarations = project.declarations;
    let checked = check::check_with_names(declarations.clone(), project.names)
        .map_err(|error| diagnostic("check", error.message, Some(error.span)))?;
    let scenario = scenario
        .map(|requested| {
            let candidates = declarations.iter().filter_map(|declaration| {
                matches!(declaration.kind, ast::DeclKind::Scenario { .. })
                    .then_some(declaration.name.as_str())
            });
            match checked.names.resolve(requested, candidates) {
                Ok(Some(name)) => Ok(name),
                Ok(None) => Err(diagnostic(
                    "view",
                    format!("unknown scenario {requested}"),
                    None,
                )),
                Err(choices) => Err(diagnostic(
                    "view",
                    format!(
                        "ambiguous scenario {requested:?}; use one of: {}",
                        choices.join(", ")
                    ),
                    None,
                )),
            }
        })
        .transpose()?;
    let names = project
        .sources
        .iter()
        .map(|source| source.name.clone())
        .collect::<Vec<_>>();
    let texts = project
        .sources
        .iter()
        .map(|source| (source.name.as_str(), source.text.as_str()))
        .collect::<Vec<_>>();
    Ok(render_view(
        &checked,
        &declarations,
        scenario.as_deref(),
        &names,
        &texts,
    ))
}

fn build_view<'a>(sources_json: &str, scenario: Option<&str>) -> Result<String, Diagnostic<'a>> {
    let sources: Vec<Source> = serde_json::from_str(sources_json)
        .map_err(|error| diagnostic("input", error.to_string(), None))?;
    if sources.is_empty() {
        return Err(diagnostic("input", "at least one source is required", None));
    }

    let files = sources
        .iter()
        .map(|source| source.name.clone())
        .collect::<Vec<_>>();
    let mut declarations = Vec::new();
    for source in &sources {
        declarations.extend(
            parser::parse(&source.name, &source.text)
                .map_err(|error| diagnostic("parse", error.message, Some(error.span)))?,
        );
    }

    let checked = check::check(declarations.clone())
        .map_err(|error| diagnostic("check", error.message, Some(error.span)))?;
    if let Some(selected) = scenario
        && !declarations.iter().any(|declaration| {
            declaration.name == selected
                && matches!(declaration.kind, ast::DeclKind::Scenario { .. })
        })
    {
        return Err(diagnostic(
            "view",
            format!("unknown scenario {selected}"),
            None,
        ));
    }

    let texts = sources
        .iter()
        .map(|source| (source.name.as_str(), source.text.as_str()))
        .collect::<Vec<_>>();
    Ok(render_view(
        &checked,
        &declarations,
        scenario,
        &files,
        &texts,
    ))
}

fn render_view(
    checked: &check::Checked,
    declarations: &[ast::Decl],
    scenario: Option<&str>,
    files: &[String],
    texts: &[(&str, &str)],
) -> String {
    view::json(
        &view::analyze_scenario(checked, declarations, scenario, texts),
        files,
    )
}

fn diagnostic(
    stage: &'static str,
    message: impl Into<String>,
    source: Option<ast::Span>,
) -> Diagnostic<'static> {
    Diagnostic {
        stage,
        message: message.into(),
        source,
    }
}

#[cfg(target_arch = "wasm32")]
mod abi {
    use super::{bound_json, check_json, view_json, view_project_json};
    use std::{
        alloc::{Layout, alloc, dealloc, handle_alloc_error},
        ptr, slice, str,
    };

    #[unsafe(no_mangle)]
    pub extern "C" fn talia_alloc(length: usize) -> *mut u8 {
        if length == 0 {
            return ptr::null_mut();
        }
        let layout = allocation_layout(length);
        // SAFETY: the non-zero layout is valid and ownership passes to the caller.
        let pointer = unsafe { alloc(layout) };
        if pointer.is_null() {
            handle_alloc_error(layout);
        }
        pointer
    }

    /// Free a pointer returned by `talia_alloc` or `talia_view_json`.
    ///
    /// `length` must be the allocation length passed to `talia_alloc`, or the
    /// returned result's four-byte prefix plus its decoded payload length.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_free(pointer: *mut u8, length: usize) {
        if !pointer.is_null() && length != 0 {
            // SAFETY: the ABI contract requires this exact pointer/length pair.
            unsafe { dealloc(pointer, allocation_layout(length)) };
        }
    }

    /// Return a length-prefixed UTF-8 JSON allocation owned by the caller.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_view_json(
        sources_pointer: *const u8,
        sources_length: usize,
        scenario_pointer: *const u8,
        scenario_length: usize,
    ) -> *mut u8 {
        let sources = unsafe { input(sources_pointer, sources_length) };
        let scenario = if scenario_pointer.is_null() {
            None
        } else {
            unsafe { input(scenario_pointer, scenario_length) }
        };
        let result = match (
            sources.map(str::from_utf8).transpose(),
            scenario.map(str::from_utf8).transpose(),
        ) {
            (Ok(Some(sources)), Ok(scenario)) => view_json(sources, scenario.map(str::to_owned)),
            _ => view_json("not valid JSON", None),
        };
        let bytes = result.as_bytes();
        let length = u32::try_from(bytes.len()).expect("view JSON fits in wasm32 memory");
        let allocation = talia_alloc(bytes.len() + 4);
        // SAFETY: `allocation` has four prefix bytes followed by `bytes.len()` payload bytes.
        unsafe {
            ptr::copy_nonoverlapping(length.to_le_bytes().as_ptr(), allocation, 4);
            ptr::copy_nonoverlapping(bytes.as_ptr(), allocation.add(4), bytes.len());
        }
        allocation
    }

    /// Lay out one state-machine diagram. The input and the length-prefixed output are the
    /// plain text of `crate::view::diagram_layout::layout`. Input that is not UTF-8 is an
    /// empty diagram.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_layout(
        input_pointer: *const u8,
        input_length: usize,
    ) -> *mut u8 {
        let text = unsafe { input(input_pointer, input_length) }
            .and_then(|bytes| str::from_utf8(bytes).ok())
            .unwrap_or("");
        result_allocation(&crate::view::diagram_layout::layout(text))
    }

    /// Resolve an in-memory file map and return length-prefixed UTF-8 JSON.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_view_project_json(
        files_pointer: *const u8,
        files_length: usize,
        entry_pointer: *const u8,
        entry_length: usize,
        scenario_pointer: *const u8,
        scenario_length: usize,
    ) -> *mut u8 {
        let files = unsafe { input(files_pointer, files_length) };
        let entry = unsafe { input(entry_pointer, entry_length) };
        let scenario = if scenario_pointer.is_null() {
            None
        } else {
            unsafe { input(scenario_pointer, scenario_length) }
        };
        let result = match (
            files.map(str::from_utf8).transpose(),
            entry.map(str::from_utf8).transpose(),
            scenario.map(str::from_utf8).transpose(),
        ) {
            (Ok(Some(files)), Ok(Some(entry)), Ok(scenario)) => {
                view_project_json(files, entry, scenario.map(str::to_owned))
            }
            _ => view_project_json("not valid JSON", "", None),
        };
        result_allocation(&result)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_bound_json(
        sources_pointer: *const u8,
        sources_length: usize,
        scenario_pointer: *const u8,
        scenario_length: usize,
    ) -> *mut u8 {
        let (sources, scenario) = unsafe {
            checking_inputs(
                sources_pointer,
                sources_length,
                scenario_pointer,
                scenario_length,
            )
        };
        result_allocation(&bound_json(sources, scenario))
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn talia_check_json(
        sources_pointer: *const u8,
        sources_length: usize,
        scenario_pointer: *const u8,
        scenario_length: usize,
        max_states: u32,
        max_millis: u32,
        graph: u32,
        unverified_view: u32,
    ) -> *mut u8 {
        let (sources, scenario) = unsafe {
            checking_inputs(
                sources_pointer,
                sources_length,
                scenario_pointer,
                scenario_length,
            )
        };
        result_allocation(&check_json(
            sources,
            scenario,
            max_states,
            max_millis,
            graph,
            unverified_view,
            1,
        ))
    }

    unsafe fn checking_inputs<'a>(
        sp: *const u8,
        sl: usize,
        cp: *const u8,
        cl: usize,
    ) -> (&'a str, Option<String>) {
        let sources = unsafe { input(sp, sl) }.and_then(|v| str::from_utf8(v).ok());
        let scenario = unsafe { input(cp, cl) }.and_then(|v| str::from_utf8(v).ok());
        match (sources, scenario) {
            (Some(sources), Some(scenario)) => {
                (sources, (!scenario.is_empty()).then(|| scenario.to_owned()))
            }
            _ => ("invalid input", None),
        }
    }

    fn result_allocation(result: &str) -> *mut u8 {
        let bytes = result.as_bytes();
        let length = u32::try_from(bytes.len()).expect("view JSON fits in wasm32 memory");
        let allocation = talia_alloc(bytes.len() + 4);
        // SAFETY: `allocation` has four prefix bytes followed by `bytes.len()` payload bytes.
        unsafe {
            ptr::copy_nonoverlapping(length.to_le_bytes().as_ptr(), allocation, 4);
            ptr::copy_nonoverlapping(bytes.as_ptr(), allocation.add(4), bytes.len());
        }
        allocation
    }

    fn allocation_layout(length: usize) -> Layout {
        Layout::array::<u8>(length).expect("ABI allocation length fits in wasm32 memory")
    }

    unsafe fn input<'a>(pointer: *const u8, length: usize) -> Option<&'a [u8]> {
        if length == 0 {
            Some(&[])
        } else if pointer.is_null() {
            None
        } else {
            // SAFETY: the ABI contract requires a readable allocation of `length` bytes.
            Some(unsafe { slice::from_raw_parts(pointer, length) })
        }
    }
}
