use super::*;

#[derive(Clone, Debug)]
pub(in crate::explore) enum Stop {
    Interrupt,
    ConfiguredMemory(String),
    Budget(crate::budget::Incomplete),
    Timeout,
}

impl Stop {
    pub(in crate::explore) fn of(
        graph: &Graph<'_>,
        budget: Option<&crate::budget::Incomplete>,
    ) -> Option<Self> {
        if let Some(message) = &graph.configured_memory_stop {
            Some(Self::ConfiguredMemory(message.clone()))
        } else if graph.interrupted {
            Some(Self::Interrupt)
        } else if let Some(budget) = budget {
            Some(Self::Budget(budget.clone()))
        } else if graph.timed_out {
            Some(Self::Timeout)
        } else {
            None
        }
    }

    pub(in crate::explore) fn of_run(options: &Options) -> Self {
        match options.budget.as_ref().and_then(|budget| budget.details()) {
            Some(details) if !trace::interrupted() => Self::Budget(details),
            _ => Self::Interrupt,
        }
    }

    pub(in crate::explore) fn cause(&self) -> String {
        match self {
            Self::ConfiguredMemory(_) => "the memory limit".into(),
            Self::Interrupt if trace::stopped_by_memory() => "the memory limit".into(),
            Self::Interrupt => "an interrupt (Ctrl-C or SIGTERM)".into(),
            Self::Budget(details) if details.budget == "max_millis" => "the time budget".into(),
            Self::Budget(_) => "the state budget".into(),
            Self::Timeout => "the timeout".into(),
        }
    }
}
