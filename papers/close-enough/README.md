# Cops who only need to get close

[Cops who only need to get close](close-enough.pdf) has no programs. [`lean/`](lean/) has a formal proof of its upper bounds, which assumes nothing.

In this version of cops and robbers the cops win as soon as one of them is within distance k of the robber. Bonato, Chiniforooshan and Prałat [conjectured in 2010](https://doi.org/10.1016/j.tcs.2010.07.003) that about √(n/k) cops are needed at most on a connected graph with n vertices. The paper proves that a constant times √(n/k) · ln(2n/k) are enough. The conjecture itself stays open.

The main tool is the method of [Siebertz and Wesolek](https://zenodo.org/records/25604552), who proved on 24 December 2026 that √n · ln n + O((ln n)²) cops are enough to catch the robber.
