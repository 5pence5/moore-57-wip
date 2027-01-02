# Reproducing the calculations

[Back to the collection](README.md)

Run these commands from a checkout of this repository with Python 3.10 or later. The scripts read local files and need no network connection. [The runner](check.py) stops on the first failure and prints the calculation that failed.

## Quick check

```sh
python3 check.py windows -v
```

This checks the [four partial graphs](examples/windows/README.md) using the Python standard library. For the seven-fibre example, look for **65,856 cross pairs**, **504 inside pentagons** and **350 of 350 improving swaps**.

## All thirty-seven scripts

Fifteen of the scripts use NumPy. Two of them also need SymPy. A sixteenth script uses SymPy alone. To run everything in a fresh environment on macOS or Linux, use

```sh
python3 -m venv .venv
.venv/bin/python -m pip install "numpy>=2" sympy
.venv/bin/python check.py -v
```

On Windows use `py -m venv .venv` and replace `.venv/bin/python` with `.venv\Scripts\python.exe`. If both are already available, `python3 check.py` runs the full set. Add `-v` to see all intermediate counts.

| Run one group | What it checks | Expected result |
|---|---|---|
| `python3 check.py parity -v` | [Paper 1](papers/petersen-parity/check_signs.py) · Signs on the Petersen and Hoffman–Singleton graphs, seeded trials and arithmetic | All 6,240 labelled one-factorisations on eight points pass the sign test. |
| `python3 check.py subgraphs -v` | [Paper 2](papers/potential-subgraphs/verify_note.py) · Rebuilds three graphs, counts transversals, tests the two named pairs of leaves, and compares the tables in the Lean files. Uses NumPy. | Four transversals through the chosen leaf of $X_{22}$, giving 224 in total. |
| `python3 check.py critical -v` | [Paper 3](papers/critical-group/check_profile.py) · Arithmetic at degree 57, and Theorem 2 on the Hoffman–Singleton graph and the 27 lines on a cubic surface | Five-rank 21 and 19 factors of order 25 in the first graph. Three-rank 7 and 5 factors of order 27 in the second. |
| `python3 check.py ranks -v` | Paper 4 · [Arithmetic](papers/rank-bounds/check_arithmetic.py), [quinary calculations](papers/rank-bounds/check_quinary.py), [determinants modulo 8](papers/rank-bounds/check_parity.py) and the [joint bound](papers/rank-bounds/check_joint_bound.py). | At $d=428$ the lower bound 2,273.4 exceeds the upper bound 2,263. At $r=439$ the bounds are 2,390.7 and 2,359. The short joint bound is $2^{2335}$ and the computed one is $2^{2951.13}$. Needs NumPy and SymPy, and takes under a minute. |
| `python3 check.py swap -v` | [Paper 5](papers/planar-swap/check_swap.py) · The 27-pattern formula on eight graphs, the full swap from 31 and from 20 patterns, and cycles drawn with one crossing. Takes about a minute. Tests planarity only if NetworkX is installed. | No failures, and 990 maps from the 6-cycle to the Petersen graph. |
| `python3 check.py rigidity -v` | [Paper 6](papers/rigidity/check_rigidity.py) · The lemmas on relabelled Hoffman–Singleton graphs, and the arithmetic of the proof | Every bound on S is at least 5,968. |
| `python3 check.py obstacles -v` | [Paper 7](papers/ruling-out/check_obstacles.py) · The two explicit matrices, numbers of relations, Krein parameters, counting rules on random patterns, and the sign construction on two smaller graphs | 3, 15 and 35 relations on the Hoffman–Singleton graph, and one result for each of 1,000 random patterns. |
| `python3 check.py latin -v` | [Paper 8](papers/latin-square-parity/check_parity.py) · Signs of linear arrays, the span of their differences, and arrays with chosen parities | Every parity vector occurs in the five complete cases, and all 512 occur for five columns at order 19. |
| `python3 check.py cycles -v` | [Paper 9](papers/cycle-lengths/check_deletions.py) · The bound on returns in exact fractions, and the construction that deletes up to 18 vertices on artificial systems of matchings. Takes about 45 seconds on four cores. The [searches](papers/cycle-lengths/) on the Hoffman–Singleton graph and smaller graphs need a C++ compiler and are not part of the full run. | Every return probability is below 1/50, and every construction (about 1,870 of them) gives one cycle through all remaining vertices. |
| `python3 check.py planes -v` | [Paper 10](papers/projective-planes/check_planes.py) · The two inequalities on relabelled planes, seven pairs of planes that are close to each other, and the Fano plane. Also the main theorem for [orders 16 to 63](papers/projective-planes/check_orders.py). Uses NumPy. The separate [search](papers/projective-planes/search_small.py) needs `python-sat` and is not part of the full run. | All seven pairs are planes with at most one change at each point and line, and every order from 16 to 63 is marked `proved`. |
| `python3 check.py planar -v` | [Paper 11](papers/planar-planes/check_planar.py) · The two exact polynomial calculations, direct counts at orders 2 and 3, and the three stored planes of order 9. Takes about a minute and a half. The [order-9 counts](papers/planar-planes/count_closed.cpp) need a C++ compiler, and the [random tests](papers/planar-planes/test_patterns.py) need NumPy, NetworkX and `opt_einsum`. Neither is part of the full run. | 40,442,139,297 maps from the chamfered cube at order 2, matching the formula. |
| `python3 check.py three -v` | [Paper 12](papers/three-branches/check_three.py) · The seven starting arrays, the two formulas, the recursion, and a complete search at degrees 4, 5 and 6. Takes about a second. | No array at degrees 4 to 6, and a verified array at every degree from 7 to 121. |
| `python3 check.py distance -v` | [Paper 13](papers/close-graphs/check_distance.py) · The closest relabellings of three small graphs, the two close graphs on 26 vertices, both switching counts, and the arithmetic for 99 vertices. Uses NumPy. Takes a few seconds. | The 26-vertex graphs differ in 8 edges each way, and no case is left at 99 vertices. |
| `python3 check.py pentagons -v` | [Paper 14](papers/pentagon-systems/check_pentagons.py) · Crossing paths in all 1,260 five-cycles of the Hoffman–Singleton graph, the three stored sets of 5-cycles, the set given by a formula, and a complete search on the 40-vertex graph. Takes about a minute. | Every 5-cycle has 0 or 3 crossing paths, and the 40-vertex graph has exactly 14 systems. |
| `python3 check.py independent -v` | Paper 15 · [The table up to 1,300 vertices](papers/independent-sets/check_sets.py), the set of size 12 and the counting identities on three graphs, and the [two infinite families](papers/independent-sets/families.py). Also [all largest sets of 17 graphs](papers/independent-sets/overlap.py) and how they overlap. Uses SymPy and NumPy. Takes a few seconds. | Exactly six parameter sets, starting with a limit of 12 on 126 vertices. No two largest sets share more than the limit allows. |
| `python3 check.py small -v` | [Paper 19](papers/small-graphs/check_cases.py) · The 23 case analyses on 13 vertices. Takes under a second. `python3 papers/small-graphs/check_cases.py all` also checks the 368 on 14 vertices, in a few seconds. The [other programs](papers/small-graphs/README.md) are not part of the full run. | `all 23 case analyses on 13 vertices proved` |
| `python3 check.py windows -v` | [Window data](examples/windows/check.py) · Permutations, route counts, pentagons, swaps and the two Petersen-free examples | Every required pair has a unique short route. |
| `python3 check.py classes -v` | [Parallel classes](examples/parallel-classes/check.py) · Expanded row orbits and exact coverage by two weight systems | After 21 classes, each of the 34,104 remaining pairs has weight 1 in each system. |
| `python3 check.py turns -v` | [Paper 16](papers/alternating-graphs/check_alternating.py) · The two known solutions, the grid description, the spectrum and triangle count at degree 4, and the algebra for three graphs. Needs NumPy and SymPy. | `all checks passed` |
| `python3 check.py order-two -v` | [Paper 17](papers/order-two/check_order_two.py) · The counts at degree 57, the case check for 162 vertices, and the conditions on the parameters. Takes under a second. A separate [test on eleven graphs](papers/order-two/test_graphs.py) needs NumPy, NetworkX and igraph, and is not part of the full run. Neither is a [comparison with the table of Nelson and Swartz](papers/order-two/check_table.py), which needs GAP and their TeX source, or a [check of the numbers in Section 6](papers/order-two/check_coprime.py), which compares with saved pages of Brouwer's tables. | `all checks pass` |
| `python3 check.py apart -v` | [Paper 18](papers/telling-apart/check_apart.py) · The constructions, the counts on random sets, the arithmetic at degree 57, and the smallest sets in four small graphs. Also [one round of probes](papers/telling-apart/check_one_round.py) in the Hoffman–Singleton graph, the [two further families](papers/telling-apart/check_families.py) in 15 cases, and [random halves of polarity graphs](papers/telling-apart/check_half.py). Uses NumPy. Takes less than a minute. The [search](papers/telling-apart/solve_hs.py) for the value 12 needs `ortools` and is not part of the full run. | Smallest sets of 3, 5, 6 and 4 vertices, and in the Hoffman–Singleton graph the largest class always meets the lower bound. |
| `python3 check.py many -v` | Paper 21 · [Shears](papers/many-branches/check_shears.py): carries out both constructions for 3 and 4 branches and compares every changed class with the target. [Joining](papers/many-branches/check_join.py): joins the arrays of paper 12 and checks every pair of leaves. Uses NumPy. Takes a few seconds. | Six lines and then eight lines, all ending in `ok`. |
| `python3 check.py robber -v` | [Paper 18](papers/telling-apart/check_robber.py) · Plays the strategy for Moore graphs on the Hoffman–Singleton graph, with the free choices made at random, and follows every answer. Takes a few seconds. The values for [polarity graphs of order 2 to 5](papers/telling-apart/small_orders.cpp) need a C++ compiler and are not part of the full run. | The robber is always found, within 14 rounds. |
| `python3 check.py dense -v` | [Paper 23](papers/dense-pieces/check_dense.py) · The five graphs, the inequality at each degree, the constants for larger girth, and samples of the construction in three families of graphs. Takes a few seconds. The [other programs](papers/dense-pieces/README.md), which make the list of five graphs and count in the Hoffman–Singleton graph, need NetworkX and are not part of the full run. | Five graphs with minimum degree 3, and every union of disjoint cycles is dense in the sense of the paper. |
| `python3 check.py hamilton -v` | [Paper 20](papers/hamilton-cycles/check_cycles.py) · The five cycles of Lemma 4.1, all 219 arrangements for Lemma 4.2, the main inequality for 4,271 parameter sets, and the sharper inequalities for 56 and 352 vertices. Uses NumPy and about 1 GB of memory. Also the [graph on 729 vertices](papers/hamilton-cycles/games729/check.py) and its 56 Hamilton cycles. Takes a few seconds. | Only 16, 56 and 352 vertices are left for section 7, and both sharper inequalities hold. The 56 cycles use each of the 40,824 edges once. |
| `python3 check.py families -v` | Paper 24 · [The two lemmas on lost edges](papers/close-families/check_steps.py) on relabelled small examples, the Latin square graphs of orders 8, 12 and 16, and [the two close quadrangles](papers/close-families/check_pairs.py) of order 8. Uses NumPy. Takes a few seconds. | The quadrangles differ in 896 incidences. |

The [programs for paper 25](papers/identifying-quadrangles/README.md) need the package `galois` and are not part of `check.py`. Neither are the programs for [paper 26](papers/recovering-sets/README.md), which need SciPy and NetworkX, or for [paper 27](papers/erased-vertices/README.md), which need `python-sat`.

## What remains to check by hand

- The small graphs test identities in known cases. They cannot validate every step of an argument at degree 57.
- The estimate of the spectrum of $X_{22}$ uses floating point. Its obstruction by counting transversals uses exact integers.
- The critical-group script checks the arithmetic and two smaller graphs. The proof of the exact sequence is in the paper and in Lean.
- The windows specify only some matchings. The two weight systems for the parallel classes are separate relaxations of a single requirement.
- In [paper 19](papers/small-graphs/README.md) the list for 14 vertices rests partly on computer programs. Lean checks that 368 listed graphs occur, and two programs agree on the full list of 379 that need a separate argument. No person has read the proofs.
- The searches in [paper 16](papers/alternating-graphs/search/README.md) at degrees 5 and 6 are not part of `check.py`. Two separately written programs agree at both degrees.

The papers and code are fully AI-generated work in progress. Running the scripts is no substitute for external peer review or formal verification.

## Lean proofs

Papers 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28 and 29 come with formal proofs in Lean 4. The READMEs for [paper 1](papers/petersen-parity/lean/README.md), [paper 2](papers/potential-subgraphs/lean/README.md), [paper 3](papers/critical-group/lean/README.md), [paper 4](papers/rank-bounds/lean/README.md), [paper 5](papers/planar-swap/lean/README.md), [paper 6](papers/rigidity/lean/README.md), [paper 7](papers/ruling-out/lean/README.md), [paper 8](papers/latin-square-parity/lean/README.md), [paper 10](papers/projective-planes/lean/README.md), [paper 12](papers/three-branches/lean/README.md), [paper 13](papers/close-graphs/lean/README.md), [paper 14](papers/pentagon-systems/lean/README.md), [paper 15](papers/independent-sets/lean/README.md), [paper 16](papers/alternating-graphs/lean/README.md), [paper 17](papers/order-two/lean/README.md), [paper 18](papers/telling-apart/lean/README.md), [paper 19](papers/small-graphs/lean/README.md), [paper 20](papers/hamilton-cycles/lean/README.md), [paper 21](papers/many-branches/lean/README.md), [paper 23](papers/dense-pieces/lean/README.md), [paper 24](papers/close-families/lean/README.md), [paper 25](papers/identifying-quadrangles/lean/README.md), [paper 26](papers/recovering-sets/lean/README.md), [paper 27](papers/erased-vertices/lean/README.md) and [paper 29](papers/graph-400/lean/README.md) explain what is proved and how to check it. The main theorem of paper 28 is in the files of paper 18. `check.py` does not run them.

## Rebuilding a PDF

The PDF and its self-contained LaTeX source sit together in each paper directory. Use a TeX distribution with `latexmk`, pdfLaTeX, the AMS packages and the standard Palatino and Helvetica font packages. For example, to build paper 2, run

```sh
cd papers/potential-subgraphs
latexmk -pdf -interaction=nonstopmode -halt-on-error potential-subgraphs.tex
```

Use the corresponding directory and source name for [paper 1](papers/petersen-parity/petersen-parity.tex), [paper 3](papers/critical-group/critical-group.tex), [paper 4](papers/rank-bounds/rank-bounds.tex), [paper 5](papers/planar-swap/planar-swap.tex), [paper 6](papers/rigidity/rigidity.tex), [paper 7](papers/ruling-out/ruling-out.tex), [paper 8](papers/latin-square-parity/latin-square-parity.tex), [paper 9](papers/cycle-lengths/cycle-lengths.tex), [paper 10](papers/projective-planes/projective-planes.tex), [paper 11](papers/planar-planes/planar-planes.tex), [paper 12](papers/three-branches/three-branches.tex), [paper 13](papers/close-graphs/close-graphs.tex), [paper 14](papers/pentagon-systems/pentagon-systems.tex), [paper 15](papers/independent-sets/independent-sets.tex), [paper 16](papers/alternating-graphs/alternating-graphs.tex), [paper 17](papers/order-two/order-two.tex), [paper 18](papers/telling-apart/telling-apart.tex), [paper 19](papers/small-graphs/small-graphs.tex), [paper 21](papers/many-branches/many-branches.tex), [paper 23](papers/dense-pieces/dense-pieces.tex), [paper 24](papers/close-families/close-families.tex), [paper 25](papers/identifying-quadrangles/identifying-quadrangles.tex), [paper 26](papers/recovering-sets/recovering-sets.tex), [paper 27](papers/erased-vertices/erased-vertices.tex), [paper 28](papers/latin-target/latin-target.tex) or [paper 29](papers/graph-400/graph-400.tex).
