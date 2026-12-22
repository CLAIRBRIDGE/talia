# Thread exit against pthread_detach

This model shows why every native worker is joined (`worker_pool.rs:10-13`).

## Measured

Clean main crashed in 4 of 116 runs at libc offset 0x9dd70, in `pthread_detach`.
A plain Rust program crashed in 2 of 32 processes, with 128 MiB stacks.

In the test machine's glibc 2.39 build, `pthread_detach` is at 0x9dd50. Offset
0x9dd70 is `testb $0x10,0x308(%rdi)`, the instruction right after
`lock cmpxchg %rdi,0x620(%rdi)`: the read of `pd->cancelhandling` after the mark.
This assumes that the crash ran on the same build, which these notes cannot show.

## Read from glibc 2.39 source, not measured

The step order comes from reading glibc 2.39 (the test machine's version), not from
tracing a run. `pthread_detach.c:36` marks the thread detached and
`pthread_detach.c:48` then reads `pd->cancelhandling`. The child sets
`EXITING_BITMASK` (`pthread_create.c:492`), reads `IS_DETACHED`
(`pthread_create.c:573`), and queues its stack (`nptl_free_tcb.c:27`,
`nptl-stack.c:100-107`). The descriptor lives on that stack.

The child does not unmap its own stack. `__nptl_free_stacks` skips a stack whose
`pd->tid` is above 0 (`nptl-stack.c:70`; the name `__nptl_stack_in_use` is
inverted, `nptl-stack.h:37`), and the kernel clears `tid` only when the thread
has gone. So the unmap comes from a later `queue_stack` over the 40 MiB limit
(`nptl-stack.c:23,105-107`), on another thread. The model has a `sibling` for
that step. A pool of workers has such siblings. This is why scenario
`dropped_uncached_alone` holds. It is a prediction from the source; no run has
measured it.

"Cached" means that the cache total stays at or below 40 MiB. One 128 MiB stack
goes over at once. Several small stacks can go over as well, so small stacks only
make this less likely.

## Scenarios

| Scenario | Handle | Trim over the limit | Later trim by another thread | Expected |
|---|---|---|---|---|
| dropped_uncached | dropped | yes | yes | Counterexample |
| dropped_cached | dropped | no | yes | Holds |
| dropped_uncached_alone | dropped | yes | no | Holds |
| joined_cached | joined | no | yes | Holds |
| joined_uncached | joined | yes | yes | Holds |

Each spec states its expectation, so `talia check` passes only with these
verdicts. Left out: more than one sibling, the setxid handshake, TLS teardown,
and stack reuse by `pthread_create`.
