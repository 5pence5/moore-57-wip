# Searches for paper 49

Run the commands from this directory. None of them is part of `check.py`.

- `gen.cpp` writes the search for the six cubic coverings (Theorem 1.4) in a form that Lean checks. Compile with `g++ -O2 -std=c++17 -o gen gen.cpp`, then run `./gen m r > c_m_r.txt` for (m, r) = (2, 2), (2, 3), (3, 2), (3, 3), (4, 2) and (4, 3). `python3 mk.py 2_2 2_3 3_2 3_3 4_2 4_3` and `python3 mkfin.py` (which calls `fin.py`) turn the output into the Lean files. `mkfin.py` needs NetworkX.
- `tri.cpp` is the search for Theorem 1.5, on cubic signed graphs with three eigenvalues. Compile with `g++ -O3 -o tri tri.cpp` and run `./tri 40`. The output is in `tri.txt`.
- `level5_ball.py X` for X = A, B, C, D and `level5_ball2.py 4 x K` for K = 0, 1, 2 show that the degrees 3 and 4 do not occur at level 5 (Theorem 6.2, part 4). They need `python-sat` and NumPy. Every case should be reported as having no solution.
- `feas.py`, `ms.py` and `sieve.cpp` look for degrees with rational multiplicities at levels 4 and above. The first two need `python-flint`. No theorem uses them.
