# Telling vertices apart by distance

[Back to the collection](../../README.md)

[The paper](metric-dimension.pdf) ([source](metric-dimension.tex)) is about distance-regular graphs. The metric dimension of a graph is the smallest number of vertices whose distances to a vertex always tell you which vertex it is. Babai proved in 1981 that it is less than 4√v ln v for every primitive distance-regular graph with v vertices.

1. The power of v falls as the diameter D grows. The metric dimension is less than 2D(1 + v^(1/m)) ln v + 1, where m is (D + 1)/2 rounded down.
2. From diameter four on, the cube root of v is enough: less than 2D(1 + 6v^(1/3)) ln v + 1.
3. Babai's method is best possible up to the factor 2D ln v. At least (v − 1)/(v − M) vertices are needed, where M is the largest number of vertices at one distance.
4. For diameter three the power drops below one half: less than 42 v^0.49 ln v + 1. So every primitive distance-regular graph of diameter at least three now has a power below Babai's.
5. For diameter three the usual conditions on the parameters cannot prove the cube root. An infinite family of parameters satisfies all of them and breaks it. But no member belongs to a graph, so the family does not answer the question.

So for diameter three the cube root stays open when most vertices are at distance two. The paper also shows where the method for 0.49 stalls. The paper says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier proof of these results, and we make no claim of priority.

- [lean](lean/) has a full Lean proof of all six theorems and of the two main propositions of Section 5.
- `search3.cpp` looks for the parameters in Section 5. Build it with `g++ -O2 search3.cpp` and run `./a.out 3 3 500 1 0`. It takes about 15 seconds and prints the six lines of the table. It uses floating-point arithmetic.
- `two_lists.py` checks the two further lists in Section 5 with exact algebra (about 15 seconds), and `product_case.py 130` makes the last table with exact fractions (a few seconds). Both need SymPy and run with `python3`. `exact_check.py` is used by `product_case.py`.
