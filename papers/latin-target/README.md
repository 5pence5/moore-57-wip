# Finding a moving target in a Latin square

[Paper](latin-target.pdf) · [LaTeX source](latin-target.tex) · Programs: [the group (Z/3)^3](check_ternary.py), [cyclic groups](check_cyclic.py)

A target moves among the cells of a Latin square of order n. In each round we learn its distance to m chosen cells. Ahirwar, Bonato, Gittins, Huang, Marbach and Zaidman proved that the least m that always works is between 2(n − 1)/3 and about n. We prove that it is about n for almost every Latin square and for the tables of the groups PSL(2, q). It does not hold for every Latin square: for the addition table of (Z/3)^k, 2n/3 + 2 are enough. So both published bounds are asymptotically tight. For group tables the number is close to n exactly when no nontrivial quotient of the group is small or abelian. For cyclic groups it is 2n/3 in the limit.

Theorem 1.1 is proved in Lean, as `latin_lower` in [`ProbeLatin.lean`](../telling-apart/lean/MetricDimension/ProbeLatin.lean). So is Theorem 1.4, as `ternary_bounds` in [`TernaryGame.lean`](../telling-apart/lean/MetricDimension/TernaryGame.lean), together with the published lower bound for every Latin square. The Lean proof shares the definition of the game with paper 18, so it is part of [that Lean project](../telling-apart/lean/README.md). The strategy behind Theorem 1.5 is `empty_box_win` in [`EmptyBox.lean`](../telling-apart/lean/MetricDimension/EmptyBox.lean), with Lemmas 5.1 and 5.2 as hypotheses. The strategy behind Theorem 1.7, on cyclic groups, is `colour_win` in [`Colour.lean`](../telling-apart/lean/MetricDimension/Colour.lean), with the facts (F1) to (F4) as hypotheses. The lemmas, these facts and the corollaries use published theorems and are not in Lean. No separate reader has checked them.

`check_ternary.py` plays the strategy for n = 27 against every position. `check_cyclic.py` checks the three colours of Lemma 6.1 for m = 4 to 119, and the argument for the last round of Theorem 1.7 in nine small cases. Both need only the Python standard library.

AI generated all of the work in this directory, and Jack Eames claims no credit for the mathematics.
