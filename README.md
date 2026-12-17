# charon-pp

`charon-pp` is zkSecurity's fork of [AeneasVerif/charon](https://github.com/AeneasVerif/charon), maintained for the formal soundness proof of Leap's Rust kernel (`leap-kernel`, in [zksecurity/leap](https://github.com/zksecurity/leap)).

In Leap's verification pipeline, `charon-pp` extracts the `leap-kernel` crate from `rustc`'s MIR into LLBC (`.llbc`) for [zksecurity/aeneas-pp](https://github.com/zksecurity/aeneas-pp) to translate into Lean 4 and for Leap's opaque-source check. It also extracts drop-elaborated MIR (`--mir elaborated`) for Leap's automated guard-drop, staged-drop, and staging-lock boundary checks.

## Relationship to upstream and Leap pins

- **Upstream base of Leap changes:** `a58d159210b3a36fedeaba4437bda896a8b12f0d` (`charon 0.1.308`)
- **Commit pinned by Leap:** `90d3f8dc4cce1bfc0be93af508ead6afee833492` (`charon 0.1.308`, branch `leap-kernel`, 5 commits over `a58d15921`, merged into `main` at `96017cc4be41cdf2eea9f10b42c38c47f7874353` over upstream `2bceb7c1162c76205ce5ad83349014980b4bf6ed`, `charon 0.1.311`)

`zksecurity/aeneas-pp` pins `90d3f8dc4cce1bfc0be93af508ead6afee833492` in its `charon-pin` file. Leap's extraction driver (`kernel/verification/aeneas/translate.sh`) checks the 7-to-40-character revision prefix reported by `charon version` against that 40-character pin and refuses to run when the reported prefix does not match.

## Changes over upstream

The five commits in `a58d15921..90d3f8dc4` extend Charon's closure analysis and `--monomorphize-mut` partial monomorphization (along with updated test expectations) so `leap-kernel` code that passes `&mut`-capturing closures through generic helpers and iterators translates cleanly to LLBC:

1. **Fixpoint closure lifetime mutability (`f514a0a1c`):** computes lifetime mutability for closure state structs to a fixpoint, including nested closures that capture other closures, so partial monomorphization treats them as infected when they capture `&mut` (`charon/src/transform/add_missing_info/compute_closure_lifetime_mutability.rs`, `charon/src/transform/mod.rs`).
2. **Specializing generic helpers for `&mut`-capturing closures (`800fc95a2`):** under `--monomorphize-mut`, specializes generic helpers called with `&mut`-capturing closures by baking in concrete closure implementations and rewriting method calls on known implementations to direct calls (`charon/src/transform/normalize/partial_monomorphization.rs`, `charon/src/transform/normalize/skip_trait_refs_when_known.rs`).
3. **Removing unmentioned trait methods (`de05ea156`):** prunes unmentioned methods from partially monomorphized trait declarations using the multi-target method reachability analysis, avoiding ill-typed methods such as `Iterator::copied` on specialized instantiations (`charon/src/transform/simplify_output/remove_unmentioned_methods.rs`, `charon/src/export/multi_target.rs`, `charon/src/transform/mod.rs`, `charon/src/transform/normalize/partial_monomorphization.rs`).
4. **Recovering closure region requirements (`ab9a09c7b`):** queries `rustc`'s borrowck consumer API when borrow-checking a typeck root and attaches the recovered closure region requirements as region outlives predicates on the closure (`charon/src/bin/charon-driver/closure_requirements.rs`, `charon/src/bin/charon-driver/driver.rs`, `charon/src/bin/charon-driver/main.rs`, `charon/src/bin/charon-driver/hax/types/new/full_def.rs`).
5. **Keeping `Fn`/`FnMut`/`FnOnce` generic (`90d3f8dc4`):** keeps the `Fn`, `FnMut`, and `FnOnce` traits generic everywhere instead of partially monomorphizing `Fn*` predicates (`charon/src/transform/normalize/partial_monomorphization.rs`).

## Building and running with Leap

To reproduce Leap's pinned extraction, check out commit `90d3f8dc4cce1bfc0be93af508ead6afee833492`. Charon drives `cargo` through `rustup` using the nightly toolchain it pins:

```bash
rustup toolchain install nightly-2026-09-17 -c rustc-dev -c llvm-tools -c rust-src -c miri
```

Build the Rust binary (`bin/charon`) with `make build-charon-rust`, or build both the Rust binary and the OCaml bindings (`charon-ml`, required when building `aeneas-pp`) with `make` after installing OCaml dependencies (`opam install . --deps-only --with-test`). When building `zksecurity/aeneas-pp` from source, `make setup-charon` inside `aeneas-pp` clones and builds this fork at the commit listed in `charon-pin`.

Leap's `kernel/verification/aeneas/translate.sh` invokes `charon` twice on `leap-kernel`:

1. Whole-crate LLBC extraction for Aeneas and the opaque-source check (`check-opaque-sources.py`), with `--preset=aeneas --no-code-duplication --monomorphize-mut=except-types --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no` plus the `--include` and `--opaque` directives in `kernel/verification/aeneas/selection.txt`.
2. Drop-elaborated MIR extraction with `--mir elaborated --rustc-arg=-Cdebug-assertions=no --rustc-arg=-Coverflow-checks=no` for Leap's guard-drop, staged-drop, and staging-lock checks (`check-guard-drops*`, `check-staged-drops*`, `check-staging-lock*`).

See `kernel/verification/aeneas/REPRODUCE.md` in `zksecurity/leap` for the full extraction and verification recipe.

## Upstream documentation and license

For general Charon documentation, see the upstream [Charon manual](https://aeneasverif.github.io/charon/manual/), the [`charon-lib` API documentation](https://aeneasverif.github.io/charon/charon_lib), and [AeneasVerif/charon](https://github.com/AeneasVerif/charon). Licensed under the Apache License, Version 2.0 ([LICENSE.md](LICENSE.md)).
