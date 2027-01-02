# Cops and vertex covers

[Cops and vertex covers](vertex-covers.pdf) has no programs. [`lean/`](lean/) has a formal proof of Theorem 1.1 and Proposition 4.1, which assumes nothing.

If k vertices of a connected graph touch all its edges, then about 2√k ln k cops can catch a robber on it, no matter how many vertices the graph has. Up to the logarithm this is the right order. The best earlier bound we found is k divided by 2^((1−o(1))√(log₂ k)), by [Bose, Esperet, Hodor, Joret, Micek and Rambaud](https://arxiv.org/abs/2602.07435).

The paper also bounds the number of cops by about D√w, up to logarithms, for graphs of treewidth w and diameter D. For graphs of large diameter it stays open whether the number of cops must be small compared with the treewidth, the treedepth or the genus.

The engine is the method of [Siebertz and Wesolek](https://zenodo.org/records/25604552).
