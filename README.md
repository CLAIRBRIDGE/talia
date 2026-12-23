[![Talia: A human-friendly, type-safe language for modeling systems](.github/readme/talia.png)](https://talia.run/)

[Documentation](https://talia.run/docs/learn/why-talia) / [Discord](https://discord.gg/4RF8W5gpVp)

Talia is a statically typed language and model checker for concurrent and distributed systems. You describe what each part of your system can do and what should always be true. If Talia finds a way to break a rule, it shows you the steps that got there.

Talia uses the semantics of TLA+. The native checker and Z3 ship in one executable, so you can run your first check without installing Java or a separate solver.

> [!NOTE]
> Talia is in beta. The language, command line and report formats may change before 1.0. See [Known limits](#known-limits).

You can also ask how a system reaches a particular state. In this [TCP model](examples/public/ports/tcp/model.tal), each peer tracks its own connection state. The `reach` check asks Talia to find a handshake that leaves both peers in `Established`.

```talia fragment
reach both_established {
  all p in peers {
    connstate[p] == Established
  }
}
```

In the trace below, A reaches `Established` at step 4 and B follows at step 5.

![Talia found a five-step TCP handshake. Peer A reaches Established on step four and peer B on step five, before the search hits its state limit.](.github/readme/handshake.gif)

## Get started with Talia 0.7

The installer uses [published releases](https://github.com/CLAIRBRIDGE/talia/releases). It supports Apple Silicon Macs (macOS 13.3+) and Linux (x86-64 or ARM64, glibc 2.31+). On Windows, see [Known limits](#known-limits).

```sh
curl -fsSL https://talia.run/install | sh
```

[Docker](https://talia.run/docs/reference/install#docker) / [Other ways to install](https://talia.run/docs/reference/install) / [Write your first model](https://talia.run/docs/learn/tutorial)

### Agent skills

Choose which skills to install for your coding agent. They cover writing models, checking application code for concurrency bugs and importing TLA+ specs (experimental).

```sh
npx skills add CLAIRBRIDGE/talia
```

[Set up your agent](https://talia.run/docs/learn/set-up-your-agent)

## Testing and conformance

| What we test | How we check it |
| --- | --- |
| Native checker | We check whether Talia and TLC, the TLA+ model checker, agree on which properties hold and which fail. |
| Symbolic checker | We compare verdicts and shortest trace lengths from Z3 and Apalache with a bound of 10 steps. |
| Compiler | We compare the initial states, reachable states and transitions of compiled models with those of independently written TLA+ specifications. |

We also introduce faults into the compiler and check that the tests catch each one. [Run the comparisons and read the results](tests/README.md#comparing-checker-results).

[Release qualification](tests/README.md#release-qualification) requires passing results for the same source on Linux x86-64, Linux ARM64 and macOS ARM64.

## Known limits

- **Windows.** Talia has no official Windows build, and none is planned. Docker uses the Linux build. Running the installer in WSL or [building from source](https://talia.run/docs/reference/install#build-from-source) on Windows is outside release testing and support.
- **Memory on macOS.** By default, the native checker starts moving data to disk at 75% of RAM and requests a stop at 90%. If you set a tight `--memory-limit`, a check that exports a graph on Linux may finish without one on macOS.
- **WebAssembly (Wasm).** The Wasm build supports only Talia’s native engine. Use the CLI for Z3, TLC or Apalache.
- **TLA+ import.** The experimental importer accepts a subset of TLA+. The verdict applies to the translated model. Use `--engine parity` to compare it with TLC on the original spec.

See [Known limits in Talia 0.7](https://talia.run/docs/reference/known-limits) for memory measurements, engine limits and workarounds.

## Contributing

You can talk through an idea on [Discord](https://discord.gg/4RF8W5gpVp). External contributors must agree on the scope with a maintainer in a [GitHub issue](https://github.com/CLAIRBRIDGE/talia/issues) before coding and link it in their pull request. Maintainers can open a pull request without an issue. The [contributing guide](CONTRIBUTING.md) covers how to build Talia and test your changes.

## Citation

If you use Talia in your research, please cite the version you used. You can find the citation details in [CITATION.cff](CITATION.cff).

## License

Talia is licensed under either of [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option.
The Talia name and marks are not covered by these licences: see [TRADEMARKS.md](TRADEMARKS.md).
