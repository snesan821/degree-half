# What was checked, and how

Version 2 · 27 December 2026 · Sri Nesan

| What | How | Result |
|---|---|---|
| Theorems 1 to 3, Corollary 4, finite simple graphs in Conjecture 5 with $d\ge2$ and $c=7.75$, Proposition 16, Theorems 17 and 18 | Proved in Lean 4.34.1 with Mathlib. `lake build` of all our modules against precompiled dependencies | No errors, no warnings. Axioms `propext`, `Classical.choice`, `Quot.sound` |
| The compiled Lean proof | Every module with definitions or proofs replayed by `leanchecker`, the checker that comes with Lean | No errors |
| Scope and inequalities of the main results | Compared with the definitions and theorem types in `Statement.lean` and `CoverStatement.lean` | Agree |
| Scope of `conjecture_five` | Compared with page 5 of Győrffy's paper | Finite simple case, $d\ge2$. See below |
| The proof in the paper, as written | Second AI reading, including the short proof of Lemma 15 | No gap known |
| Single steps and small games, in numbers | `python3 verify.py` | All checks pass |
| The remark after Proposition 16, the comparisons in Section 1, Section 9 apart from Theorem 17, the two paragraphs after the proof of Theorem 18 | Hand arguments and `verify.py` | **Not in Lean** |
| Theorem 17 | The printed proof was written and checked by hand by Claude Opus 5.6 from Beck's pages 238 to 244 and the Lean proof by Claude Fable 5.2. No separate reader has seen the printed proof | Agrees with `log_rank` and `plane_sharp` |
| Section 10 on infinite graphs | Read step by step in a second session, which had not written it. The case of full plays was then added to the Lean proof | No gap. Credit, scope and wording were corrected |
| Historical comparisons | Compared with the papers listed below | See below |
| The paper as a whole | Refereeing by a mathematician | Not done |

## What is new compared with version 1

- The upper error on graphs is of order $\sqrt{d\log d}$ in place of $d^{3/4}\log d$. This is the order in the conjecture. The sharper minimum in Theorem 1(a) improves on the trivial bound starting at $d=1800$.
- Hypergraphs are new, with the same upper order for each fixed rank and with repeated edges. An example shows that the rank must enter.
- Theorem 17 gives Beck's lower bound for large rank with explicit constants and a proof in Lean. That the logarithm is needed on hypergraphs is Beck's result of 2008.
- Section 10 on infinite graphs is new.
- Maker's lower bound is new. Beck’s regular-graph degree excess has coefficient $1/15$, here $1/5$.
- The method for Breaker keeps the plan of version 1: one inequality for every price vector, parts that expand, and one reply for all price vectors. Its other steps, the electrical estimate, the chains of forecasts and the voltage bound, are replaced by a comparison of averages over growing balls. The parts now form a cover and may overlap.

## Lean

**What Lean guarantees.** The twelve theorems in [Statement.lean](lean/Statement.lean) and the nine in [CoverStatement.lean](lean/CoverStatement.lean) follow from the definitions in those files and in Mathlib, and so do the theorems on infinite graphs in the folder [Infinite](lean/Infinite) with the definitions there. You have to trust Lean's kernel, the three axioms, and your own reading of the definitions.

**What Lean does not guarantee.** Outside Lean are the wording of the proofs in the paper, the comparisons with other bounds in Section 1, the remark after Proposition 16, Section 9 apart from Theorem 17, the end of Section 10 and everything about who proved what before.

**Choices in the statement.**

- The moves are labels. A map sends each label to its set of vertices. Two labels may have the same vertices, and a label may have none. For a graph the labels are the edges.
- The game is defined by its positions. `BreakerKeeps` says that Breaker has a legal reply to every move of Maker after which he can go on. He must reply if an edge is left. A last move of Maker without a reply is checked as well.
- `KeepsLead` asks for the bound after every round. `KeepsScore` asks only for the final position.
- Maker has a definition of her own, `MakerForces`. It asks for a condition on the final position. That exactly one of the two players succeeds is proved and not assumed.
- $d$ and $r$ are natural numbers. `graph_lead` and `board_lead` also allow $d=0$, when all leads are zero. `large_rank` also covers $d=0$ on a board with no labels.
- On infinite graphs Breaker's strategy for short plays is a function of the list of Maker's moves. For full plays it sees only the position and Maker's last move, so it needs no memory.
- `FullPlay` contains the start, every position one round later, and the union of every nonempty chain of its positions. So it contains all positions of plays whose rounds are numbered by ordinals. `full_play_ends` shows that some full play uses up all edges, so the final scores are not statements about nothing.
- In `infinite_score` the graph is only assumed countable. On a finite graph no play has infinitely many rounds, so the theorem says nothing there. Lean proves both lower bounds of Theorem 18(c), but the inequality between them only for $d\ge17$. For smaller $d$ it is a short hand argument in the paper.
- `free_edges` and `full_copies` have one copy of $K_4$ for each natural number. Theorem 18(d) says infinitely many copies.
- `log_rank` and `plane_sharp` give a final lead of at least $\lfloor x\rfloor+1$, where $x$ is $\frac14\sqrt{d\log r}$ or $\frac14\sqrt{d\log d}$. This is more than $x$. In `planeBoard` the labels are the points $(x,y)$ over the integers modulo a prime, and the vertices are the lines $y=mx+b$ and $x=c$.
- `few_common` is Beck's bound with free parameters, for the lead after a round, and `lead_at_end` carries it to the end of the game. The other theorems in `CoverStatement.lean`, on covering codes and nets, are not used in the paper.
- The average degree in `maker_lead` is the sum of the degrees divided by the number of vertices.

**Differences from the paper.** Lemma 15, the estimate for the random walk, has another proof in Lean than in the paper. The statements are the same. Section 11 describes the other differences.

**The conjecture.** Győrffy labels Conjecture 5 folklore on p. 5. It asks for $\delta_B(G)\ge d/2-c\sqrt{d\log d}$ for any $d$-regular graph with some positive constant. Definitions 1–3 on p. 3 concern simple graphs and the largest final minimum degree Breaker can secure. The text makes no finite restriction and discusses infinite boards on p. 6. Here `conjecture_five` gives a single constant $c=7.75$ for all finite simple graphs with $d\ge2$. A single edge refutes the literal $d=1$ reading.

**The ending on infinite graphs.** Győrffy counts Breaker's edges "at the end of the game" (Definition 3, p. 3) and never says when an infinite game ends, although he states values for the infinite regular tree (p. 6), the infinite grid (Theorem 8) and infinite disjoint unions (Lemma 14, p. 10). Theorem 18 treats two endings. The one where play goes on until no edge is free fits his results better. If play stops after one round for each natural number and Breaker's own edges count, Theorem 18(d) contradicts Lemma 14. His Definition 2 also describes the game by Maker's goal, a number of edges at one vertex. If only that goal counts, Theorem 18(b) gives the constant 7.75 on every infinite graph for both endings. For short plays on uncountable graphs no bound for Breaker's own edges can hold, since some vertex has no taken edge.

**How the build was tested.** The sources were copied into a fresh folder without build outputs, and `build.sh` ran there with a local copy of the precompiled packages pinned in `lake-manifest.json`. It compiled the 55 project modules and replayed 53 of them with `leanchecker`, one process per module. The other two, `Half.lean` and `Infinite.lean`, only import the rest. A fresh dependency download is unchecked.

## Numerical tests

Run `python3 verify.py`. It needs only the standard library.

- **The bounds.** It finds the values of $d$ in the README and tests the shorter bounds $15.5\sqrt{d\log d}$ and $31.2\sqrt{d\log((r-1)d)}$ on many values of $d$.
- **The numbers in the proof.** It samples the scale inequalities of Section 4 and the growth in Lemma 10 on a grid of $d$ up to $10^{90}$, in floating point. The last step of Section 7 is checked exactly as an inequality between polynomials.
- **Lemmas 5 and 6.** It approximates minimizers on 60 random dependency graphs with up to six vertices and tests the inequality of Lemma 6 about 39,000 times, with both signs.
- **Lemma 9.** It tests the removal of a set from a part on 40,000 random examples in the simplest case, where all vertices depend on each other.
- **Lemma 12.** In the same simplest case it minimizes the slack in the two transfer estimates over sampled price vectors. The slack stayed nonnegative.
- **Lemma 15.** It compares the estimate with exact counts for $1\le n\lt400$ and for $n=2000$ and $n=5000$.
- **Maker's strategy.** It plays the strategy on six graphs with up to 130 vertices against three simple opponents and checks growth in each answered round before the target has been reached and checks the final lead.
- **The game.** A plain search plays out $K_4$, $K_5$, $K_{3,3}$, the 8-cycle and the cube. Breaker gets an edge at every vertex of $K_4$, $K_{3,3}$ and the cube, as Győrffy states. On a single edge he gets none. Additional tests cover an empty board, empty edges, parallel edges and a final move without a reply. It also plays out the example of Theorem 2(b) up to $d=4$.
- **Theorem 17.** It evaluates the inequality of the proof on a grid of $r$ and $d$ and plays Maker's weights on the affine planes of order 7, 13 and 23 against two simple opponents. There it checks the loss of the total weight in every round and the final lead.
- **Section 10.** It tests the constant 8, searches one copy of $K_4$ for Theorem 18(d) and plays the pairs of the regular tree on finite pieces.

No finite sample proves the theorems. Breaker's strategy was never played. It is an existence proof and gives no fast way to find the reply.

Every page of the PDF was looked at as a picture.

## Readings by AI models

The following checks were made by AI models.

- **The results.** GPT-6.3 Astra found them and proved them in Lean. Before merging, Claude Opus 5.6 read that proof line by line and tried to break the three steps that are new: the overlap of parts, the reply that works for all price vectors, and the count of random walks. It found no gap.
- **Second reading.** A separate AI reading of version 2 began with Sections 5 to 7 and checked the walk count independently of the formal proof. It led to clarifications of empty parts, the common reply, the short count and the scope of the results.
- **Attack on the proof.** Claude Fable 5.2 went through the statements in Lean and the proofs of Sections 3 to 8 by hand and with its own programs. It found no error in them. It found that Beck's Theorem 16.4 was missing, and wrote `CoverStatement.lean` and its proof.
- **Section 10.** Claude wrote it and its Lean proof. A second session read it as a referee. It found no wrong step, added full plays to the Lean proof, credited the pairs in the tree to Győrffy and Balogh and stated more carefully which bound holds for which ending.

## Sources

- **József Beck, 2008.** [Combinatorial Games: Tic-Tac-Toe Theory](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf). Pages [231](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=246) to [234](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=249) describe the work of Székely and Beck on the complete graph. Page 234 has Theorem 16.3 with the constant $1/15$. [Page 241](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=256) has Theorem 16.4 on $n$-uniform $D$-regular hypergraphs in which two points lie in at most $D_2$ common sets. His points are our edges and his sets our vertices, so $n$, $D$ and $D_2$ are our $d$, $r$ and $\lambda$. He does not state who starts. In his proof Maker moves first ([p. 239](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=254)). The proof uses approximations for large $n$, so we take from it the order and not a constant for a given $d$. [Page 243](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=258) has Corollary 2 on projective planes, and pages 243 and 244 say that it is sharp up to a constant factor. [Page 244](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) has Szabó's bound and Open Problem 16.1. The linked scan runs 15 pages ahead. Beck measures the excess of Maker's degree over $d/2$. The lead is twice that, so his bound is a lead of $2\sqrt d/15$.
- **Noga Alon, Michael Krivelevich, Joel Spencer and Tibor Szabó, 29 September 2005.** [Discrepancy Games, Theorem 1 and Section 3, item 2](https://doi.org/10.37236/1948). The theorem has an even board and the balancing player first. Parity and move order can add up to two units of discrepancy, hence one unit of degree.
- **Lajos Győrffy, 11 August 2026.** [Degree Game for Special Regular Graphs, arXiv:2608.11007v1](https://arxiv.org/abs/2608.11007v1). [Page 5](https://arxiv.org/pdf/2608.11007v1#page=5) labels Conjecture 5 folklore and motivates it by a static colouring argument with the local lemma. [Page 6](https://arxiv.org/pdf/2608.11007v1#page=6) has the pairs in the infinite regular tree, credited to Balogh.
- **Lajos Győrffy, 11 August 2026.** [Chooser-Picker Degree Games for Regular Graphs, arXiv:2608.11035v1](https://arxiv.org/abs/2608.11035v1). [Page 4](https://arxiv.org/pdf/2608.11035v1#page=4) has the weaker folklore conjecture with the error $o(d)$.
- **Kaizhe Chen, Xiaonan Chen and Haotian Yang, 21 August 2026.** [A One-Third Bound for the Maker–Breaker Degree Game, arXiv:2608.20644v1](https://arxiv.org/abs/2608.20644v1). [Page 2](https://arxiv.org/pdf/2608.20644v1#page=2) has Theorem 1.1. [Page 3](https://arxiv.org/pdf/2608.20644v1#page=3) has their Lemma 2.2 on cliques in the Shearer region. Their expansion is our equation (3). Their strict constraint differs from our weak one. [Page 7](https://arxiv.org/pdf/2608.20644v1#page=7) asks for the asymptotic value.
- **Nathan Bowler, Florian Gut, Attila Joó and Max Pitz, 2023.** [Maker–Breaker games on $K_{\omega_1}$ and $K_{\omega,\omega_1}$, arXiv:2201.08681v2](https://arxiv.org/abs/2201.08681v2). [Page 1](https://arxiv.org/pdf/2201.08681v2#page=1) lets the turns run through the ordinals until all edges are claimed. This is the full play of Section 10.
- **Padmini Mukkamala and Dömötör Pálvölgyi, 2010.** [Almost optimal pairing strategy for Tic-Tac-Toe with numerous directions, arXiv:1005.5469](https://arxiv.org/abs/1005.5469). [Pages 3 and 4](https://arxiv.org/pdf/1005.5469#page=3) carry pairing strategies from finite to infinite boards by compactness.
- **Sri Nesan, 26 December 2026.** [Version 1 of this paper](https://github.com/snesan821/degree-half/tree/bf00ac32c5be2315d29bb50df4843d2b4bb3b1e1), p. 1, has the lead coefficient 2800 and the degree coefficient 1400.

We know of no earlier proof of the conjecture, for finite or infinite graphs. For infinite graphs an AI assistant searched on 27 December 2026 and found only the $\lfloor d/4\rfloor$ bound, the grid and the regular tree in Győrffy's paper. For finite graphs we made no new search for this version. Later revisions of the papers above are unchecked.
