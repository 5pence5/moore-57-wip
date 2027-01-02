# A gap in Desargues' theorem for finite planes

[Back to the collection](../../README.md)

[The paper](desargues-gap.pdf) ([source](desargues-gap.tex)) asks whether a finite projective plane can satisfy Desargues' theorem almost always, but not always. In a plane of order n there are about n¹¹ configurations with the centre off the axis. Either all of them close, or a share of at least c/√n fails, for a constant c > 0. In Hall planes at most a share of about 10/√n fails, so this is the right order of magnitude. Version 2 adds this bound. Version 1 had only the bound of about n⁹/8 failures, which is still in the paper. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves both lower bounds. The bound for Hall planes is by hand.
- [`check_hall.py`](check_hall.py) builds Hall planes of orders 9, 16, 25 and 49 and samples configurations. Run `python3 check_hall.py`. It needs only Python and takes a few seconds.
