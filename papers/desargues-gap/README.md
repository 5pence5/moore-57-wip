# A gap in Desargues' theorem for finite planes

[Back to the collection](../../README.md)

[The paper](desargues-gap.pdf) ([source](desargues-gap.tex)) asks whether a finite projective plane can satisfy Desargues' theorem almost always, but not always. In a plane of order n there are about n¹¹ configurations with the centre off the axis. Either all of them close, or at least about n⁹/8 fail. In Hall planes at most a share of about 10/√n fails. The smallest possible share stays open. The paper says nothing about whether the graph of degree 57 exists.

AI generated all of the research, proofs, code and text. Nobody has reviewed the paper externally. We make no claim of priority.

- [`lean/`](lean/) proves the main theorem. The bound for Hall planes is by hand.
- [`check_hall.py`](check_hall.py) builds Hall planes of orders 9, 16, 25 and 49 and samples configurations. Run `python3 check_hall.py`. It needs only Python and takes a few seconds.
