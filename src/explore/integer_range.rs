use super::*;

impl IntegerRangeTracker {
    pub(super) fn parked_bytes(&self) -> usize {
        self.first
            .lock()
            .expect("integer range tracker poisoned")
            .as_ref()
            .map_or(0, |(source, _)| memory::span_storage(source))
    }

    pub(super) fn record(&self, value: i64, source: &Span) {
        if i32::try_from(value).is_ok() || self.seen.load(Ordering::Relaxed) {
            return;
        }
        if self
            .seen
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            *self.first.lock().expect("integer range tracker poisoned") =
                Some((source.clone(), value));
        }
    }

    pub(super) fn warning(&self) -> Option<trace::Warning> {
        self.first
            .lock()
            .expect("integer range tracker poisoned")
            .clone()
            .map(|(source, value)| trace::Warning {
                kind: trace::WarningKind::OutsideTlcRange,
                message: "values exceed TLC's 32-bit range; TLC cannot cross-check this model"
                    .into(),
                source,
                value: Some(trace::Value::Int(value.to_string())),
                places: Vec::new(),
                trace: None,
            })
    }
}

impl std::fmt::Display for RuntimeError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.source.file.is_empty() {
            return write!(output, "Talia: {}", self.message);
        }
        write!(
            output,
            "Talia {}:{}:{}: {}",
            crate::artifact::diagnostic_text(&self.source.file),
            self.source.line,
            self.source.column,
            self.message
        )
    }
}
