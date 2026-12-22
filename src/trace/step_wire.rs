use super::*;

#[derive(Clone, Debug)]
pub(crate) struct DisplayedJob {
    pub job: JobReport,
    pub forms: Vec<StepForm>,
    pub index_results: Vec<DisplayedJob>,
}

impl std::ops::Deref for DisplayedJob {
    type Target = JobReport;
    fn deref(&self) -> &JobReport {
        &self.job
    }
}

impl Serialize for DisplayedJob {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let mut wire =
            report_wire::JobReportWire::with_forms(&self.job, Some(self.forms.as_slice()));
        wire.index_results = report_wire::IndexResults::Displayed(&self.index_results);
        wire.serialize(serializer)
    }
}

pub(super) struct TraceWire<'a> {
    pub trace: &'a Trace,
    pub forms: Option<&'a [StepForm]>,
}

impl Serialize for TraceWire<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let Some(forms) = self
            .forms
            .filter(|forms| forms.len() == self.trace.steps.len())
        else {
            return self.trace.serialize(serializer);
        };
        let steps = self
            .trace
            .steps
            .iter()
            .zip(forms)
            .map(|(step, form)| StepWire::new(step, form))
            .collect::<Vec<_>>();
        let mut object = serializer.serialize_struct("Trace", 2)?;
        object.serialize_field("steps", &steps)?;
        object.serialize_field("end", &self.trace.end)?;
        object.end()
    }
}

#[derive(Serialize)]
pub(super) struct StepWire<'a> {
    index: usize,
    initial: bool,
    action: ActionWire<'a>,
    #[serde(skip_serializing_if = "none")]
    branch: &'a Option<String>,
    changes: &'a [Change],
    #[serde(skip_serializing_if = "none")]
    mapped: &'a Option<BTreeMap<String, BTreeMap<String, Value>>>,
    #[serde(skip_serializing_if = "none")]
    fits: &'a Option<String>,
}

#[derive(Serialize)]
struct ActionWire<'a> {
    name: &'a str,
    arguments: Vec<ArgumentWire<'a>>,
    source: &'a Option<Span>,
    call: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    instance: Option<&'a str>,
    #[serde(skip_serializing_if = "known")]
    arguments_known: bool,
    #[serde(skip_serializing_if = "known")]
    name_known: bool,
}

#[derive(Serialize)]
struct ArgumentWire<'a> {
    name: &'a str,
    value: &'a Value,
    role: ArgumentRole,
}

impl<'a> StepWire<'a> {
    pub(super) fn new(step: &'a Step, form: &'a StepForm) -> Self {
        let arguments = step
            .action
            .arguments
            .iter()
            .enumerate()
            .map(|(position, argument)| ArgumentWire {
                name: &argument.name,
                value: &argument.value,
                role: form
                    .roles
                    .get(position)
                    .copied()
                    .unwrap_or(ArgumentRole::Argument),
            })
            .collect();
        Self {
            index: step.index,
            initial: step.initial,
            action: ActionWire {
                name: &step.action.name,
                arguments,
                source: &step.action.source,
                call: &form.call,
                instance: form.instance.as_deref(),
                arguments_known: form.arguments_known,
                name_known: form.name_known,
            },
            branch: &step.branch,
            changes: &step.changes,
            mapped: &step.mapped,
            fits: &step.fits,
        }
    }
}

fn none<T>(value: &&Option<T>) -> bool {
    value.is_none()
}

fn known(value: &bool) -> bool {
    *value
}
