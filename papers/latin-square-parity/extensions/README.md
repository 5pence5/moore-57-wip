# What Latin square parity can prove

**January 2027 update.** Start with the [two follow-up papers and their reproducible checks](papers/README.md). These working drafts strengthen the first two results of the exploratory review. AI generated the work. Neither main theorem has yet been independently checked end to end.

- [Growth with every labelled sign](papers/Latin-square-growth.pdf) proposes the order of growth $n^{1/5}/(\log n)^4$ for all compatible line signs, up to a constant. The proof uses the representations in Korsky's preprint and the verified Dirichlet GRH theorem. The finite example at order 25,248 is independent of those analytic estimates.
- [Signed completion](papers/Signed-Latin-completion.pdf) gives a bounded difference between ordinary and signed thresholds, with loss at most 172 for one square, and a multiplicity bound with slack.
- [OpenAI maths review](papers/OpenAI-math.md) identifies the GRH result and proves a quantitative obstruction to using the balanced covering counterexamples as partial arrays.

## Earlier exploratory review

The following records the first version. Its Beth comparison and 264 bound are superseded by the papers above.

**Work in progress, 1 January 2027.** AI generated this companion note, its proofs and the checks. They have not been externally peer reviewed. Jack Eames claims no credit for the mathematics.

Read the [research note](Latin-square-method.pdf) or its [LaTeX source](Latin-square-method.tex). The starting point is [Working Paper 8 at commit 7c59cb7](https://github.com/5pence5/moore-57-wip/blob/7c59cb7c90733a890eb788c1c00fa14224b22eb1/papers/latin-square-parity/latin-square-parity.tex), including its new Section 5. The Lean files accompanying that paper do not certify these extensions.

## First result to check

An orthogonal array with $k$ columns and order $N$ represents $k-2$ mutually orthogonal Latin squares. Proposition D, pages 13–15, proposes the following bounds at every sufficiently large order.

| Parity data | Range of columns |
| --- | --- |
| Aggregate signs, Section 5 of the paper | $k \le (N/9)^{1/29.6}$ |
| Aggregate signs, proposed | $k \le N^{1/14.8}$ |
| Every compatible individual line sign, even order | $k \le N^{1/14.8}$ |
| Every compatible individual line sign, arbitrary order | $k \le N^{1/15.8}$ |

The key change is to allow a composite regular block order $q$. Make a sign change in one copy of the array on an odd prime factor. Two applications of the dimension-two lower sieve then choose the ingredients of Wilson's construction directly. This recovers Beth's exponent for aggregate parity. The stronger line result uses a product of order $q+1$ as well.

In particular, review uniformity in the forbidden residues, the margin between the sieve exponents 4.26655 and 4.2666, and the assignments of exceptional labels. The asymptotic bounds give no practical threshold. A remaining question is whether the line result can attain the same exponent at odd orders.

## Other results and limitations

- **Pages 2–5.** For fixed width, the ordinary and sign-prescribed completion thresholds differ by at most a constant per line. This transfers progress on ordinary completion. The Daykin–Häggkvist quarter bound remains open.
- **Pages 6–8.** Identical labelled signs coexist with different transversal and mate behaviour. The order-ten projection tests eliminate none of the 512 candidates. An exact square-root construction, a single-edge change beyond it and a disjoint-trade bound distinguish three different questions.
- **Pages 9–12.** Field-plane signs can be counted and sometimes reconstructed. A proposed higher-strength extension reduces consistency to line and Latin square face conditions.
- **Page 16.** Applying Bean's even-count theorem to the inversion polynomials bounds the number of clues saved by a full sign profile.
- **Page 17.** Sources and mathematical inputs. No priority claim is made.

## Reproduce the computations

Use Python 3.10 or later, standard library only, with assertions enabled. From this directory run

```sh
python3 verify.py
python3 extra.py
python3 boundary.py
python3 higher.py
python3 growth.py
python3 clues.py
```

The scripts print results to standard output. Each has a corresponding text transcript. The transcript for verify.py is checks.txt. To compare all six outputs byte for byte on a Unix system, run

```sh
set -e
for name in verify extra boundary higher growth clues
do
    expected="${name}-checks.txt"
    if [ "$name" = verify ]; then expected=checks.txt; fi
    python3 "${name}.py" > "${name}.run"
    diff -u "$expected" "${name}.run"
done
```

| Script | Scope |
| --- | --- |
| [verify.py](verify.py) | Computes ranks from local permutations, then builds and checks three full targets at each of orders 138 and 711. It also verifies the examples at orders seven and eight, the order-ten projection counts and the small field-plane counts. The optional --quick argument skips order 711. |
| [extra.py](extra.py) | Enumerates the reduced squares and row matchings at orders four and six. Checks the reconstruction criterion over the rationals for normalised deletions. |
| [boundary.py](boundary.py) | Constructs 23 order-49 arrays and checks an order-81 trade by recomputing all 406 pair signs. |
| [higher.py](higher.py) | Computes the ranks of the face equations and checks conditional permutations directly on all 42,875 words of a strength-three example. |
| [growth.py](growth.py) | Constructs complete arrays of orders 201 and 306. At orders 1,568 and 4,046 it checks differences inside each type of block and the rank of their images in the whole space, without building full arrays. Checks 360 integer choices separately. |
| [clues.py](clues.py) | Counts all completions of the displayed clue sets and groups them by their full sign profiles. |

Rank computations certify the span for the tested choices, assuming the additivity proved in the note. Finite tests alone cannot establish an asymptotic statement. To rebuild the PDF, run pdflatex twice on Latin-square-method.tex with a standard TeX Live installation including the Palatino and Helvetica font packages.
