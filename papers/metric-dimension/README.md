# Telling vertices apart by distance

[Back to the collection](../../README.md)

[The paper](metric-dimension.pdf) ([source](metric-dimension.tex)) is about distance-regular graphs. The metric dimension of a graph is the smallest number of vertices whose distances to a vertex always tell you which vertex it is. Babai proved in 1981 that it is less than 4√v ln v for every primitive distance-regular graph with v vertices.

1. The power of v falls as the diameter D grows. The metric dimension is less than 2D(1 + v^(1/m)) ln v + 1, where m is (D + 1)/2 rounded down.
2. From diameter four on, the cube root of v is enough: less than 2D(1 + 6v^(1/3)) ln v + 1.
3. Babai's method is best possible up to the factor 2D ln v. At least (v − 1)/(v − M) vertices are needed, where M is the largest number of vertices at one distance.

4. For diameter three the usual conditions on the parameters cannot prove the cube root. An infinite family of parameters satisfies all of them and breaks it. The first six members do not belong to any graph, and we do not know about the others.

So diameter three stays open when most vertices are at distance two. The paper says nothing about whether a graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. Our searches found no earlier proof of these results, and we make no claim of priority.

- [lean](lean/) has a full Lean proof of all four theorems. The proof that the first six members do not exist is on paper only.
- `search3.cpp` looks for the parameters in Section 5. Build it with `g++ -O2 search3.cpp` and run `./a.out 3 3 500 1 0`. It takes about 15 seconds and prints the six lines of the table. It uses floating-point arithmetic.
