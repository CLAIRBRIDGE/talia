use super::*;
use crate::explore::worker_panic::LockAny;
use std::sync::Condvar;

#[derive(Default)]
pub(super) struct ReverseParents {
    ticket: Mutex<Option<(Fingerprint, u64)>>,
    finished: Condvar,
}

impl ReverseParents {
    pub(super) fn before(&self, index: usize) -> Result<(), String> {
        if index == 0 {
            let (ticket, _) = self
                .finished
                .wait_timeout_while(self.ticket.lock_any(), Duration::from_secs(5), |t| {
                    t.is_none()
                })
                .unwrap();
            if ticket.is_none() {
                return Err("parent 1 did not finish the forced mixed chunk".into());
            }
        }
        Ok(())
    }
    pub(super) fn after(
        &self,
        index: usize,
        seen: &Visited,
        buffer: &seen::Buffers,
    ) -> Result<(), String> {
        let mut handoff = self.ticket.lock_any();
        let (fp, ticket) = if index == 1 {
            buffer
                .first_pending_ticket()
                .ok_or("later parent made no pending claim")?
        } else {
            handoff.ok_or("earlier parent finished before the later claim")?
        };
        let owner = seen.pending_parent(fp, ticket)?;
        crate::observe::engine_event("forced_parent_finished", || {
            serde_json::json!({
                "position":index, "ticket":ticket, "owner":owner, "worker":format!("{:?}",thread::current().id())
            })
        });
        if index == 1 {
            *handoff = Some((fp, ticket));
            self.finished.notify_one();
        }
        Ok(())
    }
}
