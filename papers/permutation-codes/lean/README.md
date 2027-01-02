# Lean proof for paper 41

Lean 4.37.1 with Mathlib (see `lean-toolchain` and `lakefile.toml`). Build with `lake build`; `lake env lean PermCode/Check.lean` prints the axioms (only `propext`, `Classical.choice`, `Quot.sound`).

| Paper | Lean |
|---|---|
| Theorem 1.1 | `PermCode.main_count` (from the hypothesis `SiftedPrimes`) |
| Proposition 3.1 | `PermCode.SiftedPrimes`: stated, not proved in Lean (it follows from Huxley–Iwaniec or Perelli–Pintz–Salerno and the linear sieve) |
| r-IPC with r ≥ n^(1/10−ε) | `PermCode.main` |
| Lemma 2.2 (fields) | `PermCode.affineSIPC`, `PermCode.hasSIPC_field`, `PermCode.hasSIPC_prime` |
| Lemma 2.3 (products) | `PermCode.SIPC.prod`, `PermCode.hasSIPC_rough` |
| Lemma 2.4 (joining) | `PermCode.join`, `PermCode.join_of_sizes` |
| Lemma 2.5 (q² + 1 points) | `PermCode.plane_code`, `PermCode.hasIPC_plane` |
| Lemma 2.6 (the design) | `PermCode.design_join` |
| choice of q | `PermCode.exists_prime_not_dvd`, `PermCode.exists_Q` |
