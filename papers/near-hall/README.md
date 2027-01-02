# Steiner triple systems close to Hall systems

[Back to the collection](../../README.md)

[The paper](near-hall.pdf) ([source](near-hall.tex)) asks how many triangles of a Steiner triple system must fail to span a plane of nine points. In a Hall triple system none fail, but such a system needs v = 3^m points. If v is not a power of 3, at least v²/180 triangles fail. The reason is a repair theorem for Latin squares: if x(yz) = (xy)(xz) fails for fewer than n²/30 of the n³ triples, then changing fewer than n/25 cells gives a Latin square in which it always holds.

It is open whether a fixed share of all triangles must fail when v is far from every power of 3. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the theorems. The fact that Hall triple systems have 3^m points is quoted from the literature.
