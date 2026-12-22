use super::engines::{ENGINES, check, tools_available};

mod tool_apalache {
    use super::*;

    #[test]
    fn a_requires_violation_of_a_library_function_names_it_qualified_on_every_engine() {
        let test = "a_requires_violation_of_a_library_function_names_it_qualified_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for engine in ENGINES.into_iter().chain(["parity"]) {
            let report = check("tests/fixtures/contracts/requires_library_name.tal", engine);
            let errors: Vec<&str> = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter_map(|job| job["error"].as_str())
                .filter(|error| error.contains("violates requires"))
                .collect();
            assert!(!errors.is_empty(), "{engine}: {report:#}");
            for error in errors {
                assert!(
                    error.contains("call to 'bits.and' violates requires"),
                    "{engine}: {error}"
                );
            }
        }
    }
}
