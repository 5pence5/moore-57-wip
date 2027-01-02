# Programs for the two rules

Run everything from this folder. The Python files need `pynauty`. Compile the C++ files with `g++ -O2 -fopenmp`, each to a program of the same name.

| File | What it does |
|---|---|
| `search.cpp` | The search that is proved right in Lean (`../lean/PetersenParity/Forced/Search.lean`), copied to C++. `./search 13 0 0 4 59` lists the complete states that Lemma 2.1 does not remove, for at most 13 vertices. `./search 16 10 1 4 37` is the search for Theorem 1.1, and `./search 11 0 0 4 1 3` starts from a vertex with three neighbours. |
| `L13.txt`, `L16.txt`, `L3.txt`, `L12.txt` | The output of these searches, and of the one for 12 vertices |
| `irr4.cpp` | A separate test of every graph on a list from `geng` |
| `s3.N.txt` | The stiff graphs on N vertices that it found, in graph6 |
| `c14x.py` | Compares the two lists on 14 vertices. Both have the same 379 graphs. It needs the output of `./search 14 0 0 4 8` in `L14.txt`. |
| `pr.hpp`, `pf.cpp`, `pg.cpp` | Find case analyses |
| `pf13*.txt`, `c14all.txt`, `miss14.txt`, `one14.txt` | The case analyses: target, start, tree. `../check_cases.py` explains the format and checks them. |
| `O.txt` | The 11 stiff graphs on 14 vertices that stay open. The first and third occur exactly when X does. |
| `u14.py` | Counts the graphs on 14 vertices that stay open: these 11 and 11 that contain X |
| `gencert.py`, `genrun.py`, `genfinal.py`, `gen14.py` | Write the generated Lean files, in this order |
