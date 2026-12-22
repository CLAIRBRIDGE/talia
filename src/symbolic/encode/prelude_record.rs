use super::*;

pub(super) struct Recording<'a> {
    pub solver: &'a mut dyn Solver,
    pub commands: Vec<String>,
}
impl Solver for Recording<'_> {
    fn raw(&mut self, command: &str) -> Result<(), String> {
        self.solver.raw(command)?;
        self.commands.push(command.into());
        Ok(())
    }
    fn declare_sort(&mut self, name: &str, arity: usize) -> Result<(), String> {
        self.raw(&format!("(declare-sort {name} {arity})"))
    }
    fn declare_const(&mut self, name: &str, sort: &str) -> Result<(), String> {
        self.raw(&format!("(declare-const {name} {sort})"))
    }
    fn declare_fun(&mut self, name: &str, arguments: &[&str], result: &str) -> Result<(), String> {
        self.raw(&format!(
            "(declare-fun {name} ({}) {result})",
            arguments.join(" ")
        ))
    }
    fn assert(&mut self, term: &str) -> Result<(), String> {
        self.raw(&format!("(assert {term})"))
    }
    fn check_sat(&mut self) -> Result<Sat, String> {
        self.solver.check_sat()
    }
    fn get_model(&mut self) -> Result<String, String> {
        self.solver.get_model()
    }
    fn get_values(&mut self, terms: &[String]) -> Result<Vec<(String, String)>, String> {
        self.solver.get_values(terms)
    }
    fn push(&mut self) -> Result<(), String> {
        self.raw("(push 1)")
    }
    fn pop(&mut self) -> Result<(), String> {
        self.raw("(pop 1)")
    }
}
