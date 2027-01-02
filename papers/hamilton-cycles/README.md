# Hamilton cycles in strongly regular graphs

[Back to the collection](../../README.md)

[The paper](hamilton-cycles.pdf) ([source](hamilton-cycles.tex)) proves that the Petersen graph is the only connected strongly regular graph without a Hamilton cycle. Brouwer and Haemers conjectured this in 2008. It says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Other AI sessions have read sections 3 to 6, and earlier write-ups of sections 2 and 7, and found no mistakes. Nobody has reviewed the paper externally. We make no claim of priority.

The proofs do not need a computer. The scripts test them.

- `check_cycles.py` needs NumPy and takes a few seconds. It follows the five cycles of Lemma 3.1, compares the main inequality with 4,271 parameter sets, and verifies the sharper inequalities for 56 and 352 vertices over all sets.
- `test_switch.py` and `test_mu2.py` test the lemmas on random graphs whose longest cycle misses a vertex.
- `test_mu1.py` carries out the construction of section 7 on artificial systems of matchings. All 430 runs gave a Hamilton cycle.
