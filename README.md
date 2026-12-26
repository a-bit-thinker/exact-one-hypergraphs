# Exact-one hypergraphs

**The divisor bound is attained at every positive integer through 19. It first fails at 20, where the exact maximum is 65.** At seven the maximum is 16.

[Read the ten-page paper](paper/exact-one.pdf) · [Typst source](paper/exact-one.typ) · [Main Lean theorems](ExactOne.lean) · [Check the statements](Check.lean) · [Examples](examples/table.txt)

Choose any subfamily of the edges of a finite hypergraph. Count the vertices belonging to exactly one chosen edge. Let $H(n)$ be the largest number of vertices in a hypergraph with no isolated vertices for which this count is always at most $n$. The edges can have different sizes. There is no cap on their number.

$$
D(n)=\sum_{j=1}^{n}\left\lfloor\frac{n}{j}\right\rfloor,\qquad
\Delta(n)=D(n)-H(n).
$$

| Budget | Divisor bound | Exact maximum | Example |
| ---: | ---: | ---: | :--- |
| 7 | 16 | **16** | [7 edges](examples/edges-7.txt) |
| 12 | 35 | **35** | [6 blocks](ExactOne/Table.lean) |
| 18 | 58 | **58** | [9 blocks](ExactOne/Table.lean) |
| 19 | 60 | **60** | [6 blocks](ExactOne/Table.lean) |
| 20 | 66 | **65** | [20 edges](examples/edges-20.txt) |

## Which claims are formalized?

[Lean](ExactOne.lean) proves $H(n)\le D(n)$, equality for $1\le n\le 19$, $H(20)=65$, and the following bound for every natural number $n$.

$$
n\le 840\,\Delta(n)+1735.
$$

In particular the gap grows at least linearly. Section 10 of the [paper](paper/exact-one.pdf) uses random rows to prove $\Delta(n)\le 8n$ for all sufficiently large $n$. Together the two bounds give $\Delta(n)=\Theta(n)$. The probabilistic argument is a paper proof and has not been formalized in Lean. Neither constant is claimed to be sharp.

## Why seven and twenty matter

The [finite question from Epoch AI](https://epoch.ai/files/open-problems/ramsey-hypergraphs.pdf) asks for at least 66 vertices at budget 20. It also lists 17 at budget 7 on page 2. Under the definition on page 1, **neither is possible**.

* At seven, repeatedly choose a minimal edge cover, set aside one private vertex per edge and keep only the chosen edges. Each edge surviving to round $j$ has $j$ distinct witnesses, so at most $\lfloor 7/j\rfloor$ edges survive. Summing gives $7+3+2+1+1+1+1=16$. The [example](examples/edges-7.txt) attains this.
* At twenty the same argument allows 66. Equality would force every round to be tight. After two rounds, 36 vertices remain on ten edge labels. The [exchange argument](ExactOne/Twenty/Final.lean) shows that no six-label cover of these rows is possible, although equality requires one. A [five-block construction](ExactOne/Block.lean) attains 65.

This corrects a number in the cited version of the question. We have no evidence about the cause of the reported discrepancy. The [general construction challenge](https://epoch.ai/frontiermath/open-problems/ramsey-hypergraphs) was already solved. The [GPT-5.4 Pro write-up](https://epoch.ai/files/open-problems/hypergraph-ramsey-gpt-5-4-pro-solution.pdf) already gives a 65-vertex example. The [Math, Inc. construction table](https://github.com/math-inc/FrontierMathOpen-Hypergraphs/blob/0f5a301e61492e0751a9ed8a04dc946f706941a5/paper/input.tex#L1022-L1040) includes examples of orders 16 and 65 at seven and twenty. Here both sizes are proved **optimal** and the least strict index is determined.

## Reproduce the checks

Use Git, [Elan](https://github.com/leanprover/elan), a POSIX shell and Python 3.10 or newer. The [toolchain](lean-toolchain) pins Lean 4.35.0. The [Lake manifest](lake-manifest.json) pins Mathlib v4.35.0 and its dependencies. The first build needs network access to fetch any missing dependencies.

```sh
git clone https://github.com/a-bit-thinker/exact-one-hypergraphs.git
cd exact-one-hypergraphs
./check.sh
```

The [script](check.sh) builds the project, checks the theorem types against the definition, prints their axioms, replays all 20 project modules in the Lean kernel and checks the saved examples. The main results depend only on `propext`, `Classical.choice` and `Quot.sound`. To replay the imported declarations as well, run this after the build.

```sh
lake env leanchecker --fresh --verbose ExactOne
```

### Inspect an example with Python alone

```sh
python3 -IBS examples/witnesses.py --edges 7
python3 -IBS examples/witnesses.py --edges 20
python3 -IBS examples/witnesses.py
```

The first two commands print comma-separated edges, with vertices numbered from 1. The last reconstructs the examples for every budget from 1 to 20 and tests **2,097,150** edge selections. In the [output table](examples/table.txt), `attaining` counts selections whose score equals the budget. Exhaustive checks on individual examples establish attainability. The upper bounds are proved separately in Lean.

## Where to read the proofs

All public declarations below are in the `ExactOne` namespace.

| Question | Files and declarations |
| :--- | :--- |
| What is being maximized? | [Hypergraph](ExactOne/Hypergraph.lean) defines `Admissible` and `sizes`. [ExactOne](ExactOne.lean) defines `H` and proves `H_spec`. |
| Why is seven 16? | [Peeling](ExactOne/Peeling.lean) proves the bound and checks a witness. [Hypergraph](ExactOne/Hypergraph.lean) proves `exact_seven`. |
| Why is twenty 65? | [Block](ExactOne/Block.lean) proves `lower_twenty`. [Twenty](ExactOne/Twenty/) proves `upper_twenty`. [Hypergraph](ExactOne/Hypergraph.lean) combines them in `exact_twenty`. |
| Why is this the first gap? | [Assemble](ExactOne/Assemble.lean) and [Table](ExactOne/Table.lean) build the earlier examples. [ExactOne](ExactOne.lean) proves `first_failure`. |
| Why does the gap grow? | [Growth](ExactOne/Growth/) uses a matching and exchanges in rounds 6, 7 and 8. [Loss](ExactOne/Growth/Loss.lean) proves `size_loss`. [ExactOne](ExactOne.lean) gives `discrepancy`. |

## Paper

a-bit-thinker. [*The first failure of the divisor bound for exact-one hypergraphs and the growth of its discrepancy*](paper/exact-one.pdf). Preprint, 26 December 2026. The background definition goes back to [Will Brian and Paul B. Larson](https://arxiv.org/abs/1908.10914v2).

To rebuild the PDF, use Typst 0.15.1 with Libertinus Serif and DejaVu Sans Mono available.

```sh
typst compile paper/exact-one.typ paper/exact-one.pdf
```

The search, proofs, formalization and writing used AI assistance, including GPT-6.3-Astra. This preprint has not undergone external peer review. No claim of priority is made.
