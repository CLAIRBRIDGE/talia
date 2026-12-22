# Your first Talia model

In this tutorial you'll write a model of an online shop and use a counterexample to find out
why a paid order can wait forever. Then you'll change what the model assumes about the
warehouse and check the same order rules again.

[Install](../reference/install.md) `talia` before you start. The native engine runs these
examples without Java or TLC.

## 1. The problem

Customers can cancel an order until the warehouse ships it. The warehouse ships only
paid orders, and the shop refunds customers who cancel after paying.

To check the design, we'll look at the refund rule and what happens after payment.

- Does the shop refund only cancelled orders?
- If an order is paid, does it eventually leave the "paid" state?

## 2. The model

Keep the shop's rules in `orders.tal` so you can try different checks without editing the shop
itself. Save the following model in that file.

```talia fragment
type Status {
  Placed
  Paid
  Shipped
  Cancelled
}

param order_count

const orders = 1..order_count

state status[orders]
state refunded[orders]

init {
  status   |-> Placed
  refunded |-> False
}

action pay(order) {
  require status[order] == Placed
  next {
    status'[order] = Paid
  }
}

env action ship(order) {
  require status[order] == Paid
  next {
    status'[order] = Shipped
  }
}

action cancel(order) {
  require status[order] == Placed || status[order] == Paid
  next {
    status'[order]   = Cancelled
    refunded'[order] = status[order] == Paid
  }
}

step {
  choose order in orders {
    choose {
      pay(order)
      ship(order)
      cancel(order)
    }
  }
}

invariant refunds_only_cancelled {
  all order in orders { refunded[order] => status[order] == Cancelled }
}

reach something_ships {
  any order in orders { status[order] == Shipped }
}

temporal paid_orders_leave_paid {
  all order in orders {
    always { status[order] == Paid => eventually { status[order] != Paid } }
  }
}
```

Follow one order through the model. `state status[orders]` gives each order its own status. In
`init`, `|->` sets the same initial value for every order, so each starts as `Placed` with its
refund flag off.

In `step`, the outer `choose order in orders` selects an order. The inner
`choose` picks one of the three actions. An action can run only if its `require` guard holds.
Its `next` block leaves everything it omits unchanged, so `pay` leaves `refunded` alone.

The `cancel` action changes the status and decides whether to refund the
customer in the same step. An unprimed name in `next` reads the old value, so
`refunded'[order] = status[order] == Paid` sets the flag to `True` exactly when the customer
had already paid.

The last three declarations tell Talia what to check.

- `invariant refunds_only_cancelled` requires every refunded order to be cancelled in every reachable state.
- `reach something_ships` asks for an example of an order that ships.
- `temporal paid_orders_leave_paid` asks whether every order that enters `Paid` eventually leaves it.

We mark `ship` as `env` because the warehouse controls shipping. We'll
see how that affects the last property in section 6.

## 3. Runs and scenarios

The model leaves `param order_count` open. Give it a value in a scenario and use a spec to say
which scenario to run and which results to accept. Save both in `orders-run.tal`.

```talia fragment
use orders *

spec main {
  allow Deadlock
  expect Counterexample for paid_orders_leave_paid
  run two_orders
}

scenario two_orders {
  order_count = 2
}
```

`use orders *` imports every name from `orders.tal`, so this file can refer to
`paid_orders_leave_paid` and `order_count` directly. See
[Projects and dependencies](projects-and-dependencies.md).

Without a fairness assumption, the system can take any enabled action or leave the state
unchanged, even forever. The first spec accounts for that possibility.

- `allow Deadlock` says it is fine for the shop to reach a state where every
  order is shipped or cancelled and nothing else can happen.
- `expect Counterexample for paid_orders_leave_paid` says that this property is
  expected to fail under this spec.
- `run two_orders` names the scenario to check.

Here `two_orders` sets `order_count` to 2, so you can watch one order progress while the other
waits.

## 4. View the order diagram

```sh
talia serve orders-run.tal
```

Open the printed address. The diagram shows the status machine drawn from your
`require` and `next` lines: `Placed → Paid → Shipped`, with `cancel` from both
`Placed` and `Paid`. It redraws whenever you save either file.

<!-- figure:OrderLifecycleFigure -->

## 5. Check it

Run the checker on the same file to see which paths through the diagram the two orders can
take.

```sh
talia check orders-run.tal
```

The first line gives an upper bound of `at most 64 states` from the declared types. The next
explains why the `temporal` check needs full states. Compare the bound with the third line,
where Talia names the spec and scenario and reports 25 states reached.

Look for a passing `refunds_only_cancelled`, a witness for `something_ships` and the expected
counterexample for `paid_orders_leave_paid`. The report here omits notes printed on stderr.

```report
at most 64 states
full states, no fingerprints: paid_orders_leave_paid checks liveness, which reads every state again after the search
orders-run.tal, spec main, scenario two_orders: 25 states, 40 transitions (native)
✓ types and ranges hold                           orders-run.tal:9
✓ refunds_only_cancelled holds                    orders.tal:52
✓ something_ships is reachable                    orders.tal:56
  0 init (orders.tal:15)
     status: {1: Placed, 2: Placed}
     refunded: {1: False, 2: False}
  1 pay(1) (orders.tal:20)
     status[1]: Placed → Paid
  2 ship(1) (orders.tal:27)
     status[1]: Paid → Shipped
  trace replayed: state 0 is an initial state, the 2 steps are steps of the model, and the last state reaches something_ships
✓ paid_orders_leave_paid has a counterexample     orders.tal:60
  0 init (orders.tal:15)
     status: {1: Placed, 2: Placed}
     refunded: {1: False, 2: False}
  1 pay(1) (orders.tal:20)
     status[1]: Placed → Paid
  2 pay(2) (orders.tal:20)
     status[2]: Placed → Paid
  ↺ stutters forever from step 2
  lasso replayed: state 0 is an initial state, the 2 steps are steps of the model, the loop closes at step 2, each fairness condition holds on the loop, and the run breaks paid_orders_leave_paid
  diagnosis: spec main has no fairness; add `spec main { fair X }`
```

Talia adds `types and ranges` to every model to check each state value against its declared
type and range. Each `replayed:` line confirms that Talia checked the trace against the model.
With several workers you may get a different trace of the same length. Use
[`--deterministic`](../reference/cli.md#check) to get the same trace on each run.

The witness shows that the warehouse can ship an order. The counterexample shows why it might
never do so. After step 2 both orders stay `Paid` forever because the spec gives the warehouse
no obligation to ship. The marker `↺ stutters forever from step 2` means the loop repeats that
single state. A trace ending in a repeating loop is a lasso, hence the final `lasso replayed`
message.

## 6. Say what the system promises

Keep `main` so you can compare the results. Add a second spec to `orders-run.tal` that makes
the warehouse responsible for shipping eligible orders.

```talia fragment
spec warehouse_works {
  fair ship
  allow Deadlock
  expect Holds for paid_orders_leave_paid
  run two_orders_fair
}

scenario two_orders_fair {
  order_count = 2
}
```

With `fair ship`, the warehouse must eventually ship each paid order that remains
eligible for shipment. When you check again, the property holds under `warehouse_works`
and still fails under `main`.

The report warns that `spec warehouse_works` assumes fairness for `ship`, an `env`
action the warehouse controls. The excerpt shows both the warning and the passing
property that depends on this assumption.

```report
warning: spec warehouse_works fairness directly covers env action ship (orders-run.tal:14)
```

```report
✓ paid_orders_leave_paid holds                    orders.tal:60
  holds only because of fair ship (fair to each order separately), orders-run.tal:14
```

Before relying on that result, check whether the warehouse really guarantees shipment. The
[fairness guide](fairness.mdx) explains weak and strong fairness and how an assumption can hide
a bug.

## 7. Break a rule on purpose

Both specs still require refunds to go only to cancelled orders. To see whether that rule
catches a mistake, loosen `pay` so a customer can pay for any order that isn't already paid.

```talia fragment
action pay(order) {
  require status[order] != Paid
  next {
    status'[order] = Paid
  }
}
```

The check exits 1 because `refunds_only_cancelled` fails under both specs. Here's the
counterexample for `main`.

```report
orders-run.tal, spec main, scenario two_orders: 49 states, 140 transitions (native)
✓ types and ranges hold                                          orders-run.tal:9
✗ refunds_only_cancelled: expected Holds, got Counterexample     orders.tal:52
  0 init (orders.tal:15)
     status: {1: Placed, 2: Placed}
     refunded: {1: False, 2: False}
  1 pay(1) (orders.tal:20)
     status[1]: Placed → Paid
  2 cancel(1) (orders.tal:34)
     status[1]: Paid → Cancelled
     refunded[1]: False → True
  3 pay(1) (orders.tal:20)
     status[1]: Cancelled → Paid
  trace replayed: state 0 is an initial state, the 3 steps are steps of the model, and the last state breaks refunds_only_cancelled
```

Read the last two steps together. Cancelling order 1 sets its refund flag, but paying again
changes only its status. The customer has the money back and the order is waiting to ship.

This is a shortest run that breaks the rule. Several workers can find different shortest runs,
so you may see order 2 instead. With `--deterministic` you'll always see order 1. Restore the
original `require` line before continuing.

## Where to go next

- [States and actions](states-and-actions.mdx): guards, simultaneous updates, the reachable state graph, and deadlocks.
- [Properties](properties.mdx): step invariants, `assert`, `reach`, `temporal`, and `expect`.
- [Use the workbench](use-the-workbench.mdx): inspect diagrams and step through traces in the browser.
