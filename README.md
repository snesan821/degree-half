# A $d/2+O(\sqrt{d\log d})$ upper bound for the Maker–Breaker degree game on finite simple $d$-regular graphs

Sri Nesan · Version 2, 27 December 2026

Two players, Maker and Breaker, take turns claiming one free edge of a finite simple $d$-regular graph, Maker first, and Maker wants many edges at a single vertex. How many can she get? **For every $d\ge2$ and every such nonempty graph the value $M$, the largest final maximum degree she can force, satisfies**

$$\frac d2+\frac15\sqrt d\ \lt\ M\ \le\ \frac d2+7.75\sqrt{d\log d},$$

**however many vertices the graph has.** So the error is known up to a factor of order $\sqrt{\log d}$. For $d\ge2$ the upper bound settles the finite simple graph case of the folklore conjecture recorded by [Győrffy, Conjecture 5, p. 5 (11 August 2026)](https://arxiv.org/pdf/2608.11007v1#page=5). The lower bound has the order found by Beck in 2008, with three times his constant.

Breaker also has a bound on Maker’s lead after every round on finite hypergraphs of rank at most $r$, with different constants. On graphs the two estimates leave open whether the logarithm is needed.

**On hypergraphs of large rank the logarithm is needed.** This is due to Beck ([Theorem 16.4 and its Corollary 2, pp. 241–244, 2008](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=256)): on a projective plane, where the rank is about $d$, Maker can force a lead of order $\sqrt{d\log d}$. Theorem 17 of the paper gives his argument with explicit constants, checked by Lean. On the affine plane of prime order $d\ge200000$ the largest lead Maker can force lies between $\frac14\sqrt{d\log d}$ and $31.2\sqrt{d\log(d^2)}$.

**Infinite graphs.** Maker's upper bound also holds on infinite $d$-regular graphs. Breaker gets at least $d/2-7.75\sqrt{d\log d}$ edges at every vertex if play goes on until no edge is free, and on countable graphs at least $d/2-8\sqrt{d\log d}$ if it stops after one round for each natural number. Győrffy's paper does not say which of the two endings it means. Maker's lower bound fails on infinite regular trees of degree 25 or more.

**Lean has checked the main results**, and the proof is written out in the [paper](paper.pdf). No mathematician has refereed it yet.

## What changed since version 1

[Version 1](https://github.com/snesan821/degree-half/tree/bf00ac32c5be2315d29bb50df4843d2b4bb3b1e1) proved $M\le d/2+1400d^{3/4}\log d$ on nonempty finite simple regular graphs for $d\ge2$.

- **The upper bound** is now $d/2+7.75\sqrt{d\log d}$. This is the order in the conjecture. The sharper bound in Theorem 1(a) improves on the trivial bound from $d=1800$ on. The displayed bound with $7.75$ is a simpler consequence.
- **Hypergraphs are new.** For each fixed $r$ the error has the same upper order, even with repeated edges.
- **Maker's side is new.** Version 1 had only the trivial lower bound $d/2$.
- **Beck's bound for large rank** has explicit constants and a proof in Lean (Theorem 17). The idea is Beck's.
- **Infinite graphs are new** (Section 10).
- **The proof** for Breaker keeps the plan of version 1 and replaces the electrical estimate by averages over growing balls. Its parts may now overlap.

## Check it yourself

**1. Read [lean/Statement.lean](lean/Statement.lean).** It defines the game on finite boards and states the results about it in full, with a short list of the Lean notation at the top. Compare it with Theorems 1 to 3 and Corollary 4 on the first two pages of the paper, and with Proposition 16. Compare Theorem 17 with `log_rank` and `plane_sharp` in [CoverStatement.lean](lean/CoverStatement.lean). For infinite graphs compare Theorem 18 with the theorems in [InfiniteGraph.lean](lean/Infinite/InfiniteGraph.lean), [FreeEdges.lean](lean/Infinite/FreeEdges.lean) and [FullPlay.lean](lean/Infinite/FullPlay.lean). Their words are defined at the top of [Strategy.lean](lean/Infinite/Strategy.lean) and FullPlay.lean. This is the part Lean cannot do for you.

**2. Let Lean check the proof.** You need Git, curl, the Lean installer [elan](https://github.com/leanprover/elan), about 12 GB of free disk space and 8 GB of memory. In a terminal, in this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command inside `lean` fetches the right version of Lean and a compiled copy of the library Mathlib, several gigabytes in all. The second checks our proof. If memory runs short, use `LEAN_NUM_THREADS=1 lake build`. After the first command, [build.sh](build.sh) runs all checks in one go: the build, a second check of the modules with `leanchecker` (one at a time, to save memory), the axioms, the numerical tests and the PDF. It also needs Python 3 and [tectonic](https://github.com/tectonic-typesetting/tectonic).

The output should contain these 32 lines, in some order, each after a prefix such as `info: Statement.lean:382:0:`, and end with `Build completed successfully`:

```text
'DegreeGame.graph_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.graphBound_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.regular_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.board_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.boardBound_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.large_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.maker_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.graph_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.conjecture_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.board_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.score_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.potential_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.covering_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.large_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.lead_at_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.few_common' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.log_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.affine_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.plane_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.net_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'DegreeGame.net_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.infinite_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.infinite_transfinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.infinite_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.infinite_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.one_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.free_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.copies_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.full_play_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.full_lead' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.full_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'Infinite.full_copies' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. An unfinished proof would show the word `sorryAx` here.

**3. If you want to follow the argument,** read Section 2 of the paper for the plan. Sections 3 to 7 have the proof for Breaker, about eight pages, and Section 8 has the proof for Maker, about three pages. Section 9 has Beck's bound for large rank. Section 10 has the infinite graphs, one page. Section 11 maps each numbered result to its Lean declarations. Lemmas 5–15 are in `lean/Half`.

## What is proved

All boards are finite, except in the last four rows of the first table. Each edge is a distinct label. Two labels may have the same set of vertices. An empty edge costs a turn. Rank at most $r$ means at most $r$ vertices per edge. On a simple graph each edge joins two distinct vertices and there are no repetitions.

Maker moves first. Breaker must reply if an edge remains. The lead at a vertex is Maker's degree minus Breaker's there. A lead guarantee holds initially and after every round, including a last Maker move with no reply. With no edges there are no rounds. Degree bounds are pointwise, so they are vacuous on an empty vertex set. The value $M$ and Breaker's optimal final minimum degree $B$ are used only on graphs with at least one vertex.

Unless specified otherwise $d\ge1$ and $r\ge2$ are integers. All logs are natural. Put $L=\log(d+1)$ for simple graphs and $L=\log((r-1)d+1)$ for hypergraphs. The lead bounds in Lean also hold for $d=0$, when every lead is zero.

**Checked by Lean**

| Result | Lean name, in `Statement.lean` if no other place is given |
|---|---|
| Simple graphs of maximum degree at most $d$. Breaker can keep Maker's lead at every vertex after every round at most $d$ and at most $10.75\sqrt{dL}+73.5L$. A last move by Maker without a reply is included. For $d\ge2$ this is at most $15.5\sqrt{d\log d}$. | `graph_lead`, `graphBound_le` |
| Nonempty simple $d$-regular graphs. The optimal final guarantees satisfy $M+B=d$ and $\frac25\sqrt d\lt 2M-d\le w(d)$, where $w(d)$ is the minimum of the first two bounds above. | `regular_graphs` |
| Nonempty simple graphs of average degree at least $d$. Maker can force a lead of at least $\lfloor\frac25\sqrt d\rfloor+1$ at the end. | `maker_lead` |
| Hypergraphs of maximum degree at most $d$, repeated edges allowed. Breaker keeps the lead at most $d$ and at most $22.05\sqrt{dL}+285.25L$. For $d\ge2$ this is at most $31.2\sqrt{d\log((r-1)d)}$. | `board_lead`, `boardBound_le` |
| No lead bound below $d$ works for all ranks. For every $d\ge1$ there is a hypergraph with $d$ edges at every vertex and $2^{d-1}$ vertices in every edge on which Maker gets all $d$ edges at some vertex. | `large_rank` |
| Minimum degree at least $d\ge2$. Breaker can finish with at least $d/2-7.75\sqrt{d\log d}$ edges at each vertex of a simple graph, or $d/2-15.6\sqrt{d\log((r-1)d)}$ on a hypergraph. If a vertex has degree exactly $d$, he cannot guarantee more than $d/2$ everywhere. | `graph_score`, `graphBound_le`, `board_score`, `boardBound_le`, `score_half` |
| Finite case of Conjecture 5. On simple $d$-regular graphs with $d\ge2$ Breaker can claim at least $d/2-7.75\sqrt{d\log d}$ edges at every vertex. | `conjecture_five` |
| For an integer target $w$, a potential satisfying (23)–(25) and $P(0,d)\ge0$ must have $w\le\sqrt{3d/8}+2$. | `potential_limit` |
| Large rank, after Beck. Every vertex lies in exactly $d$ edges, every edge has at least $r\ge200000$ vertices, two edges have at most one common vertex, and $\log r\le d/100$. Maker can finish with a lead above $\frac14\sqrt{d\log r}$. | `log_rank` in `CoverStatement.lean` |
| The affine plane of prime order $d\ge200000$, with the points as edges and the lines as vertices. Maker can finish with a lead above $\frac14\sqrt{d\log d}$, and Breaker can keep every lead after every round at most $31.2\sqrt{d\log(d^2)}$. | `plane_sharp`, `affine_plane` in `CoverStatement.lean` |
| Infinite simple graphs of maximum degree at most $d$, where $d\ge2$. Breaker keeps the lead at every vertex after every round at most $w(d)$, also if play goes on after infinitely many rounds. | `infinite_lead`, `full_lead` in `Infinite` |
| Infinite $d$-regular graphs with $d\ge2$, played until no edge is free. Maker never has more than $d/2+7.75\sqrt{d\log d}$ edges at a vertex, and Breaker ends with at least $d/2-7.75\sqrt{d\log d}$ at every vertex. | `full_score`, `full_play_ends` |
| Countable infinite $d$-regular graphs with $d\ge2$, one round for each natural number. Breaker can play so that every edge is taken and he has at least $(d-w(d))/2-1$ and at least $d/2-8\sqrt{d\log d}$ at every vertex. | `infinite_score`, `infinite_conjecture` |
| Infinitely many disjoint copies of $K_4$, one for each natural number. Breaker can guarantee an edge at every vertex if play goes on until no edge is free, but not if it stops after one round for each natural number. | `full_copies`, `free_edges` |

**Not checked by Lean**

| Result | What it rests on |
|---|---|
| The best target in this potential class is $(\beta+o(1))\sqrt d$, with $\beta\approx0.4052$ | A short remark in Section 8 of the paper |
| The numbers below | `verify.py` |
| The comparison of the bounds for other ranks | Section 9 of the paper, with Beck's Theorem 16.4 |
| Infinite hypergraphs, infinite graphs of minimum degree $d$, uncountable graphs when play stops early, and the infinite regular tree | Two short paragraphs at the end of Section 10 |

**From which $d$ on do the bounds say something?** The lead never exceeds $d$.

| Board | Lead below $d$ | Lead below $d/2$ | Lead below $d/3$ |
|---|---:|---:|---:|
| Simple graphs | 1,800 | 6,364 | 13,798 |
| Graphs with multiple edges | 8,843 | 30,759 | 66,211 |
| Hypergraphs, $r=3$ | 9,597 | 33,035 | 70,739 |
| Hypergraphs, $r=10$ | 11,212 | 37,922 | 80,480 |

On regular graphs a lead below $d/2$ means that Maker's degree is below $3d/4$, and a lead below $d/3$ means below $2d/3$.

For $d=1$ the conjecture with $\log d$ would claim $1/2$, which is false for a single edge.

## Who proved what before

[Beck’s Open Problem 16.1, p. 244 (2008)](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) asks whether Breaker can hold Maker to at most $cd$ for some $c\lt3/4$ on regular graphs, and whether $c=1/2+o(1)$ is possible.

| Who | Maker's largest degree on $d$-regular graphs | Condition |
|---|---|---|
| [Beck, Theorem 16.3, p. 234 (2008)](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=249) | at least $d/2+\sqrt d/15$ | finite simple regular graph |
| This version | more than $d/2+\sqrt d/5$ | $d\ge1$ |
| Szabó, pairing bound, [credited by Beck, p. 244](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) | at most $3d/4$ | $4$ divides $d$ |
| [Alon, Krivelevich, Spencer and Szabó (2005)](https://doi.org/10.37236/1948) | at most $d/2+O(\sqrt{d\log(2n)})$ | $n$ vertices |
| [Chen, Chen and Yang, p. 2 (21 August 2026)](https://arxiv.org/pdf/2608.20644v1#page=2) | at most $2d/3+\sqrt{d\log d}$ | $d$ above a threshold. Answers Beck's first question for large $d$. |
| Version 1 of this paper | at most $d/2+1400d^{3/4}\log d$ | $d\ge2$. Answers Beck's second question. |
| This version | at most $d/2+7.75\sqrt{d\log d}$ | $d\ge2$ |

These bounds leave open whether the logarithm is needed on graphs, even on complete graphs. On hypergraphs the answer has been known since 2008: by [Beck's Theorem 16.4, p. 241](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=256), Maker's lead on a projective plane of order $q$ has order at least $\sqrt{q\log q}$, and Beck notes on [pp. 243–244](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=258) that this is sharp up to a constant factor.

[AUDIT.md](AUDIT.md) lists the sources. We know of no earlier proof of the finite case of the conjecture, but we made no new search for this version.

## The idea

**Breaker.** Give the vertices prices. A test adds up Maker's leads at those prices and reserves a budget for the edges still free. If a payment is needed, normalize the price of the attacked edge to one and choose a test whose need is close to the supremum. A cheapest cover for that test identifies a reply. In a simple graph an uncovered edge instead pays the smaller endpoint price.

Why does the same reply pay under every other test? Add a little of the second price vector to the first one and look at the share that belongs to the second. At the attacked edge this share is known. A logarithmic charge in the budget makes the share change little from a small set of vertices to a larger one. For a covered attack, follow the averages from each edge to their common part. For an uncovered attack, compare just the more expensive endpoint with the attacked edge. The balls gain mass quickly because a cover of least cost has no sets that grow slowly, so the total error does not depend on the size of the graph.

**Maker.** Until she reaches the target she chooses the edge with the greatest sum of endpoint weights. These come from the expected squared positive excess over a threshold under fair coin tosses. Once a vertex reaches the target at a round boundary, she takes free edges there until it is safe. The coins only define the values. Her strategy is deterministic and easy to compute.

## Related

[breaker-degree](https://github.com/snesan821/breaker-degree) is about another Maker–Breaker game, in which Maker wants a whole winning set.

## Files

| File | What it is |
|---|---|
| [paper.pdf](paper.pdf), [paper.tex](paper.tex) | The paper, 17 pages |
| [lean/Statement.lean](lean/Statement.lean) | The game and the results in Lean |
| [lean/CoverStatement.lean](lean/CoverStatement.lean) | Theorem 17 in Lean, with related bounds for covering codes and nets of lines that the paper does not use |
| [lean/Half](lean/Half) | The Lean proof. `Checks.lean` tests empty boards, an empty edge, a single ordinary edge, a triangle and two parallel edges. |
| [lean/Infinite](lean/Infinite) | Theorem 18 on infinite graphs in Lean, statements and proofs |
| [build.sh](build.sh) | Rebuilds and checks everything |
| [AUDIT.md](AUDIT.md) | What was checked and how, sources and limits |
| [verify.py](verify.py) | Numerical tests of single steps and small games. Run `python3 verify.py`. They do not prove the theorems. |

To rebuild the PDF run `pdflatex paper.tex` twice, or use any other LaTeX program.

## Who did what

OpenAI’s GPT-6.3 Astra found and wrote the proof of version 1. Anthropic’s Claude Opus 5.6 checked it, wrote parts of its Lean proof and prepared its statement file. For version 2 GPT-6.3 Astra found and formalised the results. Claude Opus 5.6 merged them, prepared the statement file and wrote the paper, with a new proof of Lemma 15. Claude also wrote Section 10 on infinite graphs and its Lean proof. Claude Fable 5.2 attacked the proof, found no error in it, pointed out Beck's Theorem 16.4 and wrote the Lean proof of Theorem 17. Sri Nesan ran the project and takes responsibility for the paper. No mathematician has refereed it yet.

Code is under the MIT License. The paper and the explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
