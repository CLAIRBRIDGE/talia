# Sources of the release license texts

`scripts/release/build_release.ts` uses these copies only for the exact package versions
and license declarations in its table. It uses the package's own license files
when available.

- `Apache-2.0-WITH-LLVM-exception.txt`: [Wasmtime's `LICENSE`](https://github.com/bytecodealliance/wasmtime/blob/c6846e13f64b07b7912d372db141397058b55f99/LICENSE), at the source revision of `cranelift-isle` 0.135.7.
- `r-efi-5.3.0-AUTHORS.txt` and `r-efi-6.0.0-AUTHORS.txt`: the [5.3.0 `AUTHORS`](https://github.com/r-efi/r-efi/blob/97b55bed1c2c91dcbf787674849f05337ff80b33/AUTHORS) and [6.0.0 `AUTHORS`](https://github.com/r-efi/r-efi/blob/7e1b0322d31d625f81a5656096330934f9cd835d/AUTHORS) files. Each contains the upstream copyright notice and full MIT grant.
- `Apache-2.0.txt` and `LGPL-2.1-or-later.txt` supply the full texts of the other two `r-efi` license options: [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0.txt) and [GNU LGPL 2.1](https://www.gnu.org/licenses/old-licenses/lgpl-2.1.txt). See the upstream `AUTHORS` files for the permission to use a later LGPL version.
