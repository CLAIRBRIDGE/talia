---
title: States and steps
draft: true
---

A Talia model describes a system as **state** and the **steps** that change it.

This one is a traffic light. `state light: Light` says the light is always one of the
three values of `Light`. `init` gives its starting value.

Each `action` is one kind of step. `require` says when the step can happen, and `next`
says what the state is after it: `light'` (read "light prime") is the new value.

`step` lists the actions that can happen. At every step the checker tries each one
whose `require` holds.

The diagram on the right is drawn from the code. Each arrow is an action, from the
state its `require` needs to the state its `next` sets.

**Try it:** add a `flash` action that can turn any light to `Yellow`. Watch the
diagram change as you type.
