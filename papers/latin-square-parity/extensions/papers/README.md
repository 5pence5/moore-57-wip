# Prescribing parities in orthogonal arrays

Two research drafts and a related design obstruction, January 2027. AI generated the mathematics, code and text. Jack Eames claims no credit for the mathematics. No external peer review or priority claim is implied.

| Draft | Main claim | Where to check it |
| --- | --- | --- |
| [I. Prescribing every line parity in large families of orthogonal Latin squares](Latin-square-growth.pdf) · [TeX](Latin-square-growth.tex) | Every compatible labelled profile at width $k \le c n^{1/5}/(\log n)^4$ at every sufficiently large order, with a sufficiently small absolute constant. | Sections 3 and 4. Section 5 gives the independent finite example at order 25,248. |
| [II. Completing partial Latin squares with prescribed line signs](Signed-Latin-completion.pdf) · [TeX](Signed-Latin-completion.tex) | At fixed width the cost of signs in the universal load threshold is bounded. At width three the bound is 172. With fixed proportional slack each profile has $n^{\Omega(n^2)}$ completions. | Sections 3 to 5. The numerical $0.231n$ consequence needs the strict fractional upper bound. |
| [OpenAI maths review and the affine-plane obstruction](OpenAI-math.md) | Family 384 supplies Dirichlet GRH. The merged lines in family 162 force a positive fraction of the point-words to change in any near-full-width partial array. | The short proof uses line intersections, occupancy and Cauchy–Schwarz. |

Here $k$ columns encode $k-2$ mutually orthogonal Latin squares. Extension I concerns growing width without fixed entries. Extension II permits fixed entries at fixed width. The two statements do not give a simultaneous growing-width completion theorem.

## Dependencies and review priorities

The starting point is [Working Paper 8](https://github.com/5pence5/moore-57-wip/blob/7c59cb7c90733a890eb788c1c00fa14224b22eb1/papers/latin-square-parity/latin-square-parity.tex). The earlier 17-page companion remains useful for its wider survey of the open questions. These drafts supersede its Propositions A and D for the stated applications.

1. Check the two replacements of admissibility by an actual prime witness against [Korsky v1](https://hexagonmath.org/pdf/2612.00072v1) in the proofs of Proposition 5.2 and Lemma 6.1. The number of rejected candidates is the critical point. The verified Dirichlet GRH input does not certify the rest of this preprint.
2. Check that every basis word in the regular-line correction can absorb the sum of its requested switches. The field order is even, and all its translations have even sign. Without that property the simultaneous operation in several coordinates could interfere.
3. Check the packing count in Extension II separately. A block can share labels with another but must avoid all previously used pairs. In the single-square bound, $10n-4$ counts unanchored appearances per part.
4. Neither the quarter endpoint nor a square-root growth bound is claimed. The growth theorem has no effective cut-off here. The use of a constant factor in the width is essential in this argument.

## Executable checks

Use Python 3.10 or later, without optimisation. The two array construction tests use NumPy. The recorded run used Python 3.12.16 and NumPy 2.3.5. Run the following from this directory.

```sh
python3 checks/signed.py
python3 checks/complete.py
python3 checks/merged.py
python3 checks/weighted.py
python3 checks/witness.py
```

| Program | What it verifies | Output |
| --- | --- | --- |
| [signed.py](checks/signed.py) | Direct local signs at widths 3 to 7. At order 164, 20,992 cells stay fixed in a simultaneous change. | [Transcript](checks/signed.txt) |
| [complete.py](checks/complete.py) | Full ranks and three complete labelled targets on the same partial inputs at orders 138 and 711. Adapted from the original companion checker. | [Transcript](checks/complete.txt) |
| [merged.py](checks/merged.py) | Six small merger models. Enumerates the minimum deletions on unsplit points and tests projections. | [Transcript](checks/merged.txt) |
| [weighted.py](checks/weighted.py) | Full arrays at orders 1,567 and 1,538 with single-edge differences. Order 27,434 checked in parts. | [Transcript](checks/weighted.txt) |
| [witness.py](checks/witness.py) | Field switches, local ingredients and all 201,981 dimensions at order 25,248 by successive ranks. Each of the 637,461,504 global words is implicit in a block. | [Transcript](checks/witness.txt) |

The last test is a constructive rank calculation. First the exceptional lines have rank 736. On their kernel the regular group totals have rank 149. The independent within-group corrections add 201,096 dimensions. No claim to have materialised the entire order-25,248 array is made. No finite check proves an eventual assertion.

## Lean scope

The following were checked with Lean 4.37.1 and Mathlib 4.37.1. The [axiom output](lean/axioms.txt) lists only the three standard Lean axioms. The two paper theorems are **not** fully formalised.

- [ConnectedSwitches.lean](lean/ConnectedSwitches.lean) proves that, given an additive set of changes including every edge toggle and walks from a root, all even vertex errors can be corrected. Constructing these switches in an array is a separate obligation.
- [LineCorrection.lean](lean/LineCorrection.lean) proves existence, necessity and uniqueness on the finite path. It is used conceptually in the proof of Proposition 3.3 in Extension II.
- [Composite.lean](lean/Composite.lean) proves the finite Wilson construction for the earlier sieve route. For an odd prime power $p$ at least $k+2$, it allows a regular order $mp$ when the stated smaller orthogonal arrays exist. This is independent of the new Korsky route.

For the GitHub checkout start here, with the original Paper 8 Lean project at `../../lean`. The downloadable archive instead includes the same pinned source subset as `paper8-lean`. In the first line substitute `paper8-lean` for `../../lean` when using that archive.

```sh
project=../../lean
runner="$PWD/lean/replay.py"
cd "$project"
lake exe cache get
lake env python3 "$runner"
```

The [runner](lean/replay.py) prepares a temporary build directory. It replaces the umbrella Mathlib import in Defs with a smaller import list and supplies the matrix diagonal simplification lemma explicitly in Sign. It checks the SHA-256 digests of all six prepared dependencies before running Lean. No input repository files are edited. The runner collects the same commands and axiom checks used for the separate module runs.

## Typesetting

Compile each TeX file twice using pdfLaTeX with the standard AMS, Palatino, Helvetica, Latin Modern, microtype, geometry, booktabs, xcolor, fancyhdr and hyperref packages. The sources include their bibliographies. No external figure files are required.
