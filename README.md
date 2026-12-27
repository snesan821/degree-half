# The Maker–Breaker degree game has value $d/2+o(d)$ on every $d$-regular graph

Sri Nesan · 26 December 2026

Two players, Maker and Breaker, take turns claiming one free edge of a finite simple $d$-regular graph, Maker first, and Maker wants many edges at a single vertex. **For every $d\ge2$ and every such nonempty graph, the largest degree Maker can force lies between $d/2$ and $d/2+1400d^{3/4}\log d$, however many vertices the graph has.**

The proof is written out in the [paper](paper.pdf) and has been checked by the proof assistant Lean. No mathematician has refereed it yet.

## Check it yourself

**1. Read one file, [lean/Statement.lean](lean/Statement.lean).** It defines the game and states every result in full, with a short list of the Lean notation at the top. Compare it with Theorem 1 and Corollary 2 on page 1 of the paper. This is the part Lean cannot do for you.

**2. Let Lean check the proof.** You need Git, curl, the Lean installer [elan](https://github.com/leanprover/elan), about 12 GB of free disk space and 8 GB of memory. In a terminal, in this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command inside `lean` fetches the right version of Lean and a compiled copy of the library Mathlib, several gigabytes in all. The second checks our proof. That took about three minutes on one processor core. If memory runs short, use `LEAN_NUM_THREADS=1 lake build`.

The output should contain these four lines, each after a prefix such as `info: Statement.lean:186:0:`, and end with `Build completed successfully`:

```text
'DegreeGame.maximum_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.regular_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.uniform_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.minimum_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. An unfinished proof would show the word `sorryAx` here.

**3. If you want to follow the argument,** read the paper. Section 8 has a table from each lemma to its Lean name and says where the Lean proof takes another way than the text.

## What is proved

| Result | Lean name in `Statement.lean` |
|---|---|
| Maximum degree at most $d$, where $d\ge2$. Breaker can keep Maker's degree minus Breaker's degree at most $2800d^{3/4}\log d$ at every vertex after every round. A last move by Maker without a reply is included. | `maximum_degree` |
| Nonempty $d$-regular graphs, where $d\ge2$. The bounds at the top of this page. | `regular_graphs` |
| The largest degree Maker can force, divided by $d$, tends to $1/2$ uniformly over all nonempty $d$-regular graphs. | `uniform_limit` |
| Minimum degree at least $d$, where $d\ge2$. Breaker can claim at least $d/2-1400d^{3/4}\log d$ edges at every vertex. | `minimum_degree` |

Logarithms are natural. The lower bound $d/2$ follows by counting.

The bounds say something only for very large $d$, above about $10^{20}$. The constant gives no numerical improvement over the trivial bound through $\log d=47$ and does give one by $\log d=48$. On regular graphs it improves $3d/4$ only for $\log d$ above about $50.2$ and $2d/3$ only above about $51.9$.

## Who proved what before

[Beck’s Open Problem 16.1, p. 244 (2008)](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) asks whether Breaker can hold Maker below $cd$ for some $c<3/4$ on regular graphs, and whether $c=1/2+o(1)$ is possible.

| Who | Maker's largest degree on $d$-regular graphs, leading term | Condition |
|---|---|---|
| Szabó, pairing bound, [credited by Beck, p. 244](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) | at most $3d/4$ | $4$ divides $d$ |
| [Alon, Krivelevich, Spencer and Szabó (2005)](https://doi.org/10.37236/1948) | $d/2$ | $n$ vertices with $\log n=o(d)$ |
| [Chen, Chen and Yang, p. 2 (21 August 2026)](https://arxiv.org/pdf/2608.20644#page=2) | at most $2d/3$ | $d$ above a threshold. Answers Beck's first question. |
| This paper | $d/2$ | none on $n$. Answers Beck's second question. |

As far as we know, Beck's second question had no earlier answer. [AUDIT.md](AUDIT.md) says where we looked. The [conjectured error of order $\sqrt{d\log d}$, p. 5 (11 August 2026)](https://arxiv.org/pdf/2608.11007#page=5) remains out of reach here.

## The idea

Give the vertices prices. A test adds up Maker's leads at those prices and reserves a budget for the edges still free. After Maker takes an edge, Breaker looks at one test that needs almost the greatest payment. A partition chosen for that test identifies a reply. Expansion inside its parts and an electrical estimate at the attacked edge show that the same reply pays enough under every other test.

## Files

| File | What it is |
|---|---|
| [paper.pdf](paper.pdf), [paper.tex](paper.tex) | The paper, 12 pages |
| [PROOF.md](PROOF.md) | The same proof as a web page |
| [lean/Statement.lean](lean/Statement.lean) | The game and the results in Lean |
| [lean/Half](lean/Half) | The Lean proof. `Checks.lean` tests the definition of the game on one edge and on a triangle. |
| [lean/LEMMA4.md](lean/LEMMA4.md) | The Lean route to Lemma 4 in words and formulas |
| [AUDIT.md](AUDIT.md) | What was checked and how, sources and limits |
| [verify.py](verify.py) | Numerical tests of single steps. Run `python3 verify.py`. They do not prove the theorem. |

To rebuild the PDF run `tectonic paper.tex`, or run `pdflatex paper.tex` twice.

## Who did what

OpenAI’s GPT-6.3 Astra found and wrote the proof. Anthropic’s Claude Opus 5.6 checked an earlier version, suggested the shorter radius and the step to minimum degree, and read this version line by line. The Lean proof was written by the same two AI models. GPT-6.3 Astra wrote the main part, and Claude Opus 5.6 wrote the files on Lemmas 3 and 4 and on the entropy function and prepared the statement file. Sri Nesan ran the project and takes responsibility for the paper. No mathematician has refereed it yet.

Code is under the MIT License. The paper and the explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
