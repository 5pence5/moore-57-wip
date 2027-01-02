# Hamilton cycles from few common neighbours

[Back to the collection](../../README.md)

[The paper](hamilton-cycles.pdf) ([source](hamilton-cycles.tex)) has two main theorems and two additions to the first. All four are [proved in Lean](lean/).

1. Take a graph on n ≥ 3 vertices in which every vertex has degree at least d and any two vertices have at most μ common neighbours. If (2μ + 3)(n − 1) ≤ 3d², it has a Hamilton cycle. The graph need not be regular, and nothing is assumed about connectivity.
2. The Petersen graph is the only connected strongly regular graph without a Hamilton cycle. Brouwer and Haemers conjectured this in 2008.

The additions say when any two vertices are the ends of a Hamilton path, and how many Hamilton cycles survive when edges are deleted at every vertex.

None of this says anything about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. The remarks between the theorems of section 3 are not in Lean and have had no second reader. We make no claim of priority. The nearest earlier result that we know of is in a 1987 paper by Thomason, which we have not read. The paper says what we know about it from a survey.

The proofs do not need a computer. The scripts test them.

- `check_cycles.py` needs NumPy and takes a few seconds. It follows the five cycles of Lemma 4.1, compares the main inequality of section 5 with 4,271 parameter sets, and verifies the sharper inequalities for 56 and 352 vertices over all sets.
- `games729/check.py` checks the strongly regular graph with parameters (729,112,1,20) and verifies that 56 Hamilton cycles use each of its edges exactly once. The cycles are in `games729/cycles.txt.gz`.
- `test_switch.py` and `test_mu2.py` test the lemmas on random graphs whose longest cycle misses a vertex.
- `test_mu1.py` carries out the construction of section 8 on artificial systems of matchings. All 430 runs gave a Hamilton cycle.
