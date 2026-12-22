# Patterns

Each pattern is a complete model in `models/`, and `talia check` on its file exits
0 with the results in its table. A `reach` expects a `Witness` by default.
The tests of the Talia repository check each model and compare each quoted block
with its file. Copy a form from here, and check your model with `talia check`.

## 1. A network that loses order and repeats messages

Keep the messages in flight in a `Set` of a message type, not in a `List`: a
delivery takes any message of the set, so the checker tries every order. A
delivery that leaves the message in the set models a duplicate. A receiver that
counts every delivery counts a repeat twice; one that remembers the ids it applied
does not.

`models/network.tal`:

```talia
# A sender sends payments to a receiver over a network that can deliver a message
# twice and in any order.
# 1. The sender sends each payment once.
# 2. The network delivers any message in flight, and may deliver it again later.
# 3. A naive receiver adds every delivery to its total.
# 4. A careful receiver remembers the ids it has applied and ignores a repeat.
# Checks: the naive total is at most the sum sent (3); the careful total is too (4).

type Message {
  Pay(id: Int, amount: Int)
}

const ids = 1..2

state sent[ids]: Bool
state in_flight: Set(Message)
state naive_total: 0..9
state careful_total: 0..9
state applied: Set(Int)

init {
  sent          |-> False
  in_flight     = {}
  naive_total   = 0
  careful_total = 0
  applied       = {}
}

# 1
action send(id) {
  require !sent[id]
  next {
    sent'[id]  = True
    in_flight' = set.insert(in_flight, Pay(id: id, amount: 1))
  }
}

# 2, 3, 4
env action deliver(id, amount) {
  require Pay(id: id, amount: amount) in in_flight
  next {
    naive_total' = naive_total + amount
    if id notin applied {
      careful_total' = careful_total + amount
      applied'       = set.insert(applied, id)
    }
  }
}

step {
  choose {
    choose id in ids { send(id) }
    choose Pay(id, amount) in in_flight { deliver(id, amount) }
  }
}

derived total_sent = {id in ids | sent[id]}.size

# 3
invariant naive_counts_once {
  naive_total <= total_sent
}

# 4
invariant careful_counts_once {
  careful_total <= total_sent
}

# 2, 3, 4
reach same_id_twice {
  total_sent == 1 && naive_total == 2 && careful_total == 1
}

spec main {
  allow Deadlock
  constraint bounded
  expect Counterexample for naive_counts_once
  expect Holds for careful_counts_once
}

derived bounded = naive_total < 9
```

| Property | Result |
| --- | --- |
| `naive_counts_once` | `Counterexample`, as its `expect` says |
| `careful_counts_once` | `Holds`, inside the constraint `bounded` |
| `same_id_twice` | `Witness` |

Deliveries can repeat indefinitely, so report the result as "holds inside the
constraint bounded" (skill `talia`, section 8). Each payment is worth one unit.
When only one ID has been sent and the naive total reaches two, the receiver
must have seen that ID twice. The careful total alone could also describe a
single delivery.

## 2. A crash that keeps the disk and loses memory

Keep what survives a crash and what does not in separate states, and make the crash
an `env` action that resets only the memory. An acknowledged fast write still
exists in memory or on disk. An acknowledged safe write is on disk. The fast
path loses its last copy if a crash falls between acknowledgement and flush.
The crash guard omits crashes with no memory to lose.

`models/crash.tal`:

```talia
# A store takes one write and acknowledges it to the client. A crash loses what is
# only in memory; what is on disk stays.
# 1. The fast path keeps the write in memory, acknowledges it, and flushes it later.
# 2. The safe path writes it to disk first, and acknowledges it after.
# 3. A crash clears memory and leaves the disk unchanged.
# Checks: an acknowledged fast write still exists in memory or on disk (1).
# An acknowledged safe write is on disk (2).

state fast_memory: Bool
state fast_disk: Bool
state fast_acked: Bool
state safe_disk: Bool
state safe_acked: Bool

init {
  fast_memory = False
  fast_disk   = False
  fast_acked  = False
  safe_disk   = False
  safe_acked  = False
}

# 1
action fast_write {
  require !fast_acked
  next {
    fast_memory' = True
    fast_acked'  = True
  }
}

# 1
action fast_flush {
  require fast_memory && !fast_disk
  next {
    fast_disk' = True
  }
}

# 2
action safe_write {
  require !safe_disk
  next {
    safe_disk' = True
  }
}

# 2
action safe_ack {
  require safe_disk && !safe_acked
  next {
    safe_acked' = True
  }
}

# 3
env action crash {
  require fast_memory
  next {
    fast_memory' = False
  }
}

step {
  choose {
    fast_write
    fast_flush
    safe_write
    safe_ack
    crash
  }
}

# 1
invariant fast_ack_is_durable {
  fast_acked => fast_disk || fast_memory
}

# 2
invariant safe_ack_is_durable {
  safe_acked => safe_disk
}

spec main {
  allow Deadlock
  expect Counterexample for fast_ack_is_durable
  expect Holds for safe_ack_is_durable
}
```

| Property | Result |
| --- | --- |
| `fast_ack_is_durable` | `Counterexample`, as its `expect` says |
| `safe_ack_is_durable` | `Holds` |

## 3. A lease that expires, and a fencing token

Model the expiry as an `env` action that can happen at any time, not as a clock
that counts ticks. The old holder still believes that it holds the lease. Only a
store that compares tokens refuses its late write.

`models/lease.tal`:

```talia
# Two clients share a lease on a store. A lease can expire at any time, and a client
# whose lease expired can still believe that it holds it.
# 1. A client takes the free lease and gets the next fencing token.
# 2. The lease expires: it is free again, and the old holder does not know.
# 3. A client that believes it holds the lease writes with its token.
# 4. The naive store accepts every write.
# 5. The fenced store refuses a token older than one it has accepted.
# Checks: no store accepts a write of an older token after a newer one (4, 5).

const clients = 1..2

state lease_free: Bool
state last_token: 0..2
state token[clients]: 0..2
state believes[clients]: Bool
state naive_newest: 0..2
state naive_older_after_newer: Bool
state fenced_newest: 0..2
state fenced_older_after_newer: Bool

init {
  lease_free               = True
  last_token               = 0
  token                    |-> 0
  believes                 |-> False
  naive_newest             = 0
  naive_older_after_newer  = False
  fenced_newest            = 0
  fenced_older_after_newer = False
}

# 1
action acquire(c) {
  require lease_free && last_token < 2
  next {
    lease_free'  = False
    last_token'  = last_token + 1
    token'[c]    = last_token + 1
    believes'[c] = True
  }
}

# 2
env action expire {
  require !lease_free
  next {
    lease_free' = True
  }
}

# 3, 4
action write_naive(c) {
  require believes[c]
  next {
    if token[c] < naive_newest { naive_older_after_newer' = True }
    if token[c] > naive_newest { naive_newest' = token[c] }
  }
}

# 3, 5
action write_fenced(c) {
  require believes[c] && token[c] >= fenced_newest
  next {
    if token[c] < fenced_newest { fenced_older_after_newer' = True }
    fenced_newest' = token[c]
  }
}

step {
  choose {
    choose c in clients {
      choose {
        acquire(c)
        write_naive(c)
        write_fenced(c)
      }
    }
    expire
  }
}

# 4
invariant naive_store_in_order {
  !naive_older_after_newer
}

# 5
invariant fenced_store_in_order {
  !fenced_older_after_newer
}

spec main {
  allow Deadlock
  expect Counterexample for naive_store_in_order
  expect Holds for fenced_store_in_order
}
```

| Property | Result |
| --- | --- |
| `naive_store_in_order` | `Counterexample`, as its `expect` says |
| `fenced_store_in_order` | `Holds` |

The `Holds` of the fenced store comes from its compare: the `require` of
`write_fenced` is the store's refusal of an older token. Copy the compare into the
store of your model, not only the property.

## 4. A read and a write in two steps, and compare and set

Split a read-modify-write into a read action and a write action when the code has
a round trip between them. A compare and set is one action: it writes only when the
value is still the one it read.

`models/compare-and-set.tal`:

```talia
# Two workers each add 1 to a shared counter.
# 1. A plain worker reads the counter, and writes back what it read plus 1, in two steps.
# 2. A careful worker reads the counter, and writes only if the counter still has the
#    value it read (compare and set); otherwise it reads again.
# Checks: when both workers are done, the plain counter is 2 (1); the careful one is (2).

type Phase {
  Start
  Read
  Done
}

const workers = 1..2

state plain: 0..2
state plain_phase[workers]: Phase
state plain_seen[workers]: 0..2
state retried: Bool
state careful: 0..2
state careful_phase[workers]: Phase
state careful_seen[workers]: 0..2

init {
  plain         = 0
  plain_phase   |-> Start
  plain_seen    |-> 0
  retried       = False
  careful       = 0
  careful_phase |-> Start
  careful_seen  |-> 0
}

# 1
action plain_read(w) {
  require plain_phase[w] == Start
  next {
    plain_seen'[w]  = plain
    plain_phase'[w] = Read
  }
}

# 1
action plain_write(w) {
  require plain_phase[w] == Read
  next {
    plain'          = plain_seen[w] + 1
    plain_phase'[w] = Done
  }
}

# 2
action careful_read(w) {
  require careful_phase[w] == Start
  next {
    careful_seen'[w]  = careful
    careful_phase'[w] = Read
  }
}

# 2
action careful_set(w) {
  require careful_phase[w] == Read
  next {
    if careful == careful_seen[w] {
      careful'          = careful_seen[w] + 1
      careful_phase'[w] = Done
    } else {
      retried' = True
      careful_phase'[w] = Start
    }
  }
}

step {
  choose w in workers {
    choose {
      plain_read(w)
      plain_write(w)
      careful_read(w)
      careful_set(w)
    }
  }
}

# 1
invariant plain_counts_both {
  all w in workers { plain_phase[w] == Done } => plain == 2
}

# 2
invariant careful_counts_both {
  all w in workers { careful_phase[w] == Done } => careful == 2
}

# 2
reach both_finish { all w in workers { careful_phase[w] == Done } }

# 2
reach retry_then_finish {
  retried && all w in workers { careful_phase[w] == Done }
}

spec main {
  allow Deadlock
  expect Counterexample for plain_counts_both
  expect Holds for careful_counts_both
}
```

| Property | Result |
| --- | --- |
| `plain_counts_both` | `Counterexample`, as its `expect` says |
| `careful_counts_both` | `Holds` |
| `both_finish` | `Witness` |
| `retry_then_finish` | `Witness` |

The count rule could hold even if no run finished. The `retry_then_finish`
witness requires a stale read, a failed comparison and a successful retry
before both workers finish. This shows one way to finish. A guarantee that
every run finishes would need a progress property.

## 5. A process, a module with `maps` and `refines`, and `--certify`

A `process` gives each member of a set a stage: the header of each member action
guards the current stage and sets the next one for a single target.
See [processes and mappings](language.md#processes-modules-and-refinement).
A module that the model loads with `use` can describe the same system more abstractly. `inst
NAME = module(...) maps { ... }` computes the module's state from the model's
state, and `refines NAME` in a spec checks three things: the mapped initial state satisfies the
module's `init`, each step of the model is a step of the module or leaves the mapped
state unchanged, and the module's `fair` clauses hold after mapping.
The module file has a `param` and no scenario, so `talia check references/models/finished.tal` stops with exit 2.

`models/finished.tal`:

```talia fragment
# The abstract view: a count of finished jobs that grows by one at a time up to a limit.

param limit: Int

state done: Int

init { done = 0 }

action finish {
  require done < limit
  next { done' = done + 1 }
}

step { finish }

spec main { allow Deadlock }
```

`models/process-refines.tal`:

```talia fragment
# Two workers each take one job and finish it, as a process with one stage per step.
# 1. A worker in stage Idle takes a job and is Busy.
# 2. A Busy worker finishes and is Done.
# 3. Seen from outside, the count of finished jobs grows by one at a time (finished.tal).
# Checks: a Done worker took a job (1, 2); the model refines the count of finished.tal (3).

use finished

const ids = 1..2

process worker(ids) tracks phase: Phase start Idle {
  Idle
  Busy
  Done
}

state taken: 0..2

init { taken = 0 }

# 1
action take(self: worker[Idle -> Busy]) {
  next { taken' = taken + 1 }
}

# 2
action finish(self: worker[Busy -> Done]) {
  next {}
}

step { worker }

# 3
inst count = finished(limit = 2) maps {
  done = {self in ids | phase[self] == Done}.size
}

# 1, 2
invariant done_took_a_job {
  {self in ids | phase[self] == Done}.size <= taken
}

spec main {
  allow Deadlock
  refines count
}
```

| Property | Result |
| --- | --- |
| `count` | `Holds`: the model refines `finished.tal` |
| `done_took_a_job` | `Holds` |

Use `talia check references/models/process-refines.tal --certify` to request
Lean checks of supported finite traces. Both jobs here return `Holds`, so
there is no failure trace to certify. An accepted trace confirms a path
through the model. Action labels and lasso traces remain outside the
[certificate scope](cli-and-limits.md#reductions-and-certificates).

## 6. Work that produces nothing

A scanner already knows key A when a cancellation request arrives. Suppose it
must notice the request by the end of the second subsequent attempt. The faulty
scanner polls only when it admits a new key. The careful scanner polls every
second attempt, including duplicates and rejected candidates.

Both scanners see the same four attempts. They reject the empty string and
admit B at most once. The wait counters read the incoming state, so they
count the attempt that observes cancellation. Each counter freezes when its
scanner notices the request or the count reaches three. Neither counter
controls when a scanner polls.

`models/cancel-poll.tal`:

```talia
# Two scanners start just after a poll with A already known.
# 1. Each scanner must notice cancellation within two more attempts.
# 2. The faulty scanner polls only on a new key. The careful one polls every second attempt.
# 3. Four attempts can finish normally, or a request can be followed only by duplicates.

state attempts: 0..4
state seen: Set(String)
state requested: Bool
state faulty_seen: Bool
state careful_seen: Bool
state faulty_wait: 0..3
state careful_wait: 0..3
state only_duplicates: Bool

init {
  attempts        = 0
  seen            = {"A"}
  requested       = False
  faulty_seen     = False
  careful_seen    = False
  faulty_wait     = 0
  careful_wait    = 0
  only_duplicates = True
}

# 1
env action cancel {
  require !requested && attempts < 4
  next { requested' = True }
}

# 1, 2, 3
action attempt(key) {
  require attempts < 4
  next {
    attempts' = attempts + 1
    if key != "" && key notin seen {
      seen' = set.insert(seen, key)
      faulty_seen' = requested
    }
    if attempts % 2 == 1 { careful_seen' = requested }
    if requested && !faulty_seen && faulty_wait < 3 { faulty_wait' = faulty_wait + 1 }
    if requested && !careful_seen && careful_wait < 3 { careful_wait' = careful_wait + 1 }
    if requested && key notin seen { only_duplicates' = False }
  }
}

step {
  choose {
    cancel
    choose key in {"A", "B", ""} { attempt(key) }
  }
}

# 1, 2
invariant faulty_bound { faulty_wait <= 2 }
invariant careful_bound { careful_wait <= 2 }

# 3
reach normal_finish { attempts == 4 && !requested && "B" in seen }
reach two_duplicates { only_duplicates && faulty_wait == 2 && careful_seen && seen == {"A"} }
reach duplicate_overrun { only_duplicates && faulty_wait == 3 && seen == {"A"} }

spec main {
  allow Deadlock
  expect Counterexample for faulty_bound
  expect Holds for careful_bound
}
```

| Property | Result |
| --- | --- |
| `faulty_bound` | `Counterexample`, as its `expect` says |
| `careful_bound` | `Holds` |
| `normal_finish` | `Witness` |
| `two_duplicates` | `Witness` |
| `duplicate_overrun` | `Witness` |

Follow `cancel` with three attempts at A. The set still contains just A, so
the faulty scanner misses every poll. After two attempts the careful scanner
has noticed the request. On the third attempt the faulty count reaches three,
while the careful count stays at two.
The duplicate witnesses isolate this order even if the checker shows a
different counterexample. The normal run admits B and finishes without a request.

The two-attempt bound in this example gives no wall-clock deadline or guarantee
of shutdown. If one attempt builds a large batch before returning,
check where that work can observe a stop. Fairness cannot enable a poll whose
guard stays false.
