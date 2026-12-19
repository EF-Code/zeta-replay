# LeanHammer v4.34.0 interoperability smoke

This is not a benchmark. LeanHammer tag `v4.34.0` resolves to `93734d62412e5af695439eab116efcece30e80a9` and built with Lean 4.34.0 in 1,382 Lake jobs. The [official tag](https://github.com/JOSHCLUNE/LeanHammer/tree/v4.34.0) documents disabling premise selection, but the example’s `duperPremises` is stale for the tag: set `duperPremisesShort := 0, duperPremisesLong := 0` instead. Serial mode was used.

* `lake env lean Smoke.lean` in the standalone Hammer checkout succeeded and reported only `propext`. Source SHA-256 `fa2048462e6cc2d276434f0171ee734593e9054c5581b10ac1251042075000b5`.
* With the Hammer Lean paths followed by the pinned ProofNet Mathlib paths in `LEAN_PATH`, `SmokeMathlib.lean` initially aborted because cvc5 FFI symbols were not registered. Explicitly loading `--load-dynlib=<Hammer checkout>/.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so` made the tactic run. It suggested `grind only`, but the in-process theorem was **rejected**: kernel error `unknown constant 'hammerMathlibSmoke._proof_1_3'`. Source SHA-256 `3d3267c38afeacf1744ecd23a3dbb5ee52ad862c13fcc582509c7f7e9685be60`.
* Independently replaying that suggested tactic in `SmokeMathlibReplay.lean` under the original Mathlib paths, with no Hammer import or native plugin, succeeded with only `Classical.choice`, `propext` and `Quot.sound`. Source SHA-256 `5716b439b961df11cdd2d3219fea96c9a65060e579c6e0681f53d837eaab1ee1`.

The integrated failed declaration is not a proof. No held-out goal or full premise-selection service was exercised. For the next benchmark, use an equal-total-budget native-only baseline, and treat LeanHammer as a separate candidate only after a pinned compatibility and exact independent replay harness is in place.
