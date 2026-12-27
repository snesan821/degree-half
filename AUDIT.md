# What was checked, and how

26 December 2026 · Sri Nesan

| What | How | Result |
|---|---|---|
| Theorem 1 and all of Corollary 2 | Proved in Lean 4.34.1 with Mathlib. `lake build` in the folder `lean` | No errors. Axioms `propext`, `Classical.choice`, `Quot.sound` |
| The compiled Lean proof | Every one of our modules replayed by `leanchecker`, the checker that comes with Lean | No errors |
| That the Lean statements say what the paper says | Compared by an AI model, Claude Opus 5.6. Short enough to compare yourself | Agree |
| The proof in the paper, as written | Three readings by an AI model before the Lean proof, two of them of an earlier version | No gap reported |
| Single steps, in numbers | `python3 verify.py` | All checks pass |
| The history and the sources | Opened on 26 December 2026, except where noted below | See below |
| The paper as a whole | Refereeing by a mathematician | Not done |

## Lean

**What Lean guarantees.** The four theorems in [Statement.lean](lean/Statement.lean) follow from the definitions in that file and in Mathlib. You have to trust Lean's kernel, the three axioms, and your own reading of the definitions.

**What Lean does not guarantee.** The Lean proof follows the paper but differs in places. Section 8 of the paper lists them. So the written argument is not checked line by line. Lean also says nothing about who proved what before, about the comparison with $3d/4$ and $2d/3$, or about the value of $\log d$ from which the bound improves the trivial one. It does check that the bound is trivial up to $\log d=47$.

**Choices in the statement.**

- Vertex types are in Lean's lowest universe, written `Type`. Every finite graph has a copy there.
- The game is defined by its positions, not by functions on histories. For a finite game with full information both descriptions give the same winner.
- Breaker must reply whenever an edge is left and cannot pass.
- The degree condition in Theorem 1 is tested at the start and after every round.
- In Corollary 2 only the final position counts.

**How the build was tested.** The project was copied to an empty folder and built with one thread, without network access and with at most 7 GB of memory. The compiled Mathlib was already on the machine at the commit given in `lake-manifest.json`. The download by `lake exe cache get` was therefore not part of the test. To repeat the replay after the build, run `lake env leanchecker Statement` in the folder `lean`. Add the module names, for example `Half.OneHalf`, to replay those as well.

**Changes made after comparing the paper with Lean.** No theorem and no constant changed. The front page now says $d\ge2$ for regular graphs, as the paper always did. For $d=1$ the upper bound is false, since a single edge gives Maker degree $1$ while the formula gives $1/2$. The paper received Section 8, and the sentence that the proof had not been verified in Lean was replaced.

## Numerical tests

Run `python3 verify.py`. It checks rational endpoints and 108 parameter samples in logarithmic coordinates, including the third index. For huge exponents it checks the proved analytic envelope. It solves small voltage systems by rational elimination, makes 1,644 rational comparisons of principal determinants under a two-copy change, and compares three charge drops with closed-form optima. It tests 60 deletions with a finite menu of forecast choices on a triangle and 180 actual-parameter deletions on subforests of a path with monotone prices. In the latter cases all minimizing parts are singletons and the resistance charge has an explicit formula.

The script also checks 6,450 ball inequalities, 1,296 pairs of prices, the clipped transfer and ten exact games. The two game scores are optimized independently. The finite menu uses artificial coefficients to exercise nontrivial partitions. No numerical optimizer, finite sample or small game establishes the unrestricted result. In particular the examples do not exercise a full nontrivial game at the theorem's degree scale.

The PDF was compiled with Tectonic, and every page was looked at as a picture.

## Readings by AI models

These are readings by AI models, not refereeing. They were made before the Lean proof existed.

Two separate Claude Opus 5.6 readings of the precursor dated 26 December 2026 reported that the argument held. A third read this version. The first two read the proof in which the singleton fee and final exponent were introduced at the end. Their counts below come from their reports. I read the test sources. The release checks are a separate implementation.

**Reader A.** The main concern was whether the voltage bound hid a dependence on graph order. A singled out the first-shell use of simplicity, the count median and expansion on all subsets of the ball, followed by the forecast maximum and the two-test calculation. The report records 350,000–400,000 random entropy and price cases, 116,280 ball checks, 104 resistance deletions on six graphs and 289 budget deletions. It did not play the strategy in the asymptotic range.

**Reader B.** B checked the cancellation of the smaller endpoint price, the supremum argument and the margin after transfer. The report records 60,870 voltage checks, 80 four-vertex budget cases, 40 resistance cases, exact games through 12 edges and heuristic play up to 1,000 vertices and degree 64. B identified an unstated threshold in a third-index estimate and weaknesses in the precursor's self-review. The estimate of 70 for two logarithms and the shorter-radius suggestion were preliminary.

**Reader C.** C read this version line by line before opening any report, recomputed every constant and found no gap. C compared PROOF.md with the paper and found the same statements and constants. The report records about 6,000 parameter values at seven scales each, 60 edge deletions for Lemma 4, 5,150 shells, 300,000 entropy cases and 600,000 reply transfers without a violation. C called Lemma 8 the weakest point and asked for a specialist to read Lemmas 4, 6, 7 and 8 first. C then checked the later edits, including the statement on minimum degree in Corollary 2, as a comparison of the two versions. C could not play the strategy at the degrees where the theorem is nontrivial.

**Scope of the revision.** The reports of A and B do not cover the single-log proof in this release. The proof uses positive prices, includes the singleton fee from the outset, changes both forecast coefficients and proves the cost comparison anew. It sets the first radius to the ceiling of $160\log d/\epsilon$. Lemma 3 replaces the earlier tail argument, and Lemma 8 compares a cap ratio below $r^{12}$ with growth of at least $r^{40}$. The original two-log estimate with 70 follows in Section 2. Only finite simple graphs are treated.

## Sources

- **József Beck, 2008.** [Combinatorial Games, p. 231](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=246) describes Székely's complete-graph bounds. [Page 234](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=249) gives Székely's Problem 1 and Theorem 16.3 on Maker's square-root excess. [Page 244](https://www.cs.umd.edu/~gasarch/COURSES/752/S22/Combgamesttt.pdf#page=259) credits Tibor Szabó with the pairing bound and states both questions in Open Problem 16.1. The page numbers here are printed pages. The linked scan runs 15 pages ahead.
- **L. A. Székely, indirect credit.** I read Beck's account and [Székely's publication list, item 22, p. 12](https://people.math.sc.edu/laszlo/pubarlatex.pdf#page=12), accessed 26 December 2026. The list gives 1985 for the proceedings paper *On two concepts of discrepancy in a class of combinatorial games*, pp. 679–683. Beck uses 1981. I did not open the original article. Its text and the reason for the date difference are unchecked. The paper cites Beck for this history.
- **Noga Alon, Michael Krivelevich, Joel Spencer and Tibor Szabó, 2005.** [Discrepancy Games, Electronic Journal of Combinatorics 12, R51](https://doi.org/10.37236/1948), Theorem 1, balances every hyperedge up to $\sqrt{2\log(2m)|e|}$ for $m$ hyperedges. Chen, Chen and Yang record on p. 1 the consequence for the degree game, $d/2-O(\sqrt{d\log n})$ for graphs on $n$ vertices with minimum degree $d$. The bound in the present paper does not depend on $n$.
- **Kaizhe Chen, Xiaonan Chen and Haotian Yang, 21 August 2026.** [A One-Third Bound for the Maker–Breaker Degree Game, arXiv:2608.20644v1, pp. 1–2](https://arxiv.org/pdf/2608.20644#page=2). Theorem 1.1 treats hypergraphs. Corollary 1.2 gives Breaker at least $d/3-\sqrt{d\log d}$ at every vertex of graphs of minimum degree $d$ beyond their threshold. On regular graphs, subtract from $d$ to answer the first part of Beck's problem. Their method uses a virtual process and the Shearer region. The present argument proves the simultaneous choice directly.
- **Lajos Győrffy, 11 August 2026.** [Degree Game for Special Regular Graphs, arXiv:2608.11007v1, p. 2](https://arxiv.org/pdf/2608.11007#page=2), Theorem 1, gives the hypercube result. [Page 5](https://arxiv.org/pdf/2608.11007#page=5), Conjecture 5, states the folklore square-root-log target as a lower bound on Breaker's minimum degree. It is an upper bound on the error in Maker's maximum. No matching lower bound is claimed.
- **Lajos Győrffy, 11 August 2026.** [Chooser-Picker Degree Games for Regular Graphs, arXiv:2608.11035v1, pp. 1–2](https://arxiv.org/pdf/2608.11035#page=2), Theorem 2, gives Picker a one-third guarantee with the power to offer pairs. [Page 4](https://arxiv.org/pdf/2608.11035#page=4), Conjecture 6, separately records the Maker–Breaker leading-term question.
- **David A. Levin and Yuval Peres, with contributions by Elizabeth L. Wilmer, second edition, 2017.** [Markov Chains and Mixing Times, pp. 126–127](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=142), Exercise 9.9(a), gives the variational formula for effective conductance. We use its reciprocal as the definition of resistance. [Pages 183–185](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=199), Theorem 13.10 and Lemma 13.13, give the level-set and Cauchy–Schwarz argument for Cheeger's inequality. They credit Sinclair and Jerrum and Lawler and Sokal for the chain inequality. Our proof applies the argument directly to the specified families of cuts. The median there is by vertex count and the measured mass is price.
- **Shaun Fallat, 2009.** [Oppenheim’s Determinantal Inequality for Certain P-matrices, CMS abstract, p. 1](https://w7.cms.math.ca/Events/winter09/abs/pdf/mts-sf.pdf). The abstract records Oppenheim's inequality for positive semidefinite matrices under entrywise multiplication. The pair-specific factor used here is proved in Section 3 by ordering that pair first inside a determinant. No general determinant inequality is assumed. When the links were tested again that evening, this server did not answer. All the others did.

## Search scope

The search on 26 December 2026 used public problem wording. No manuscript, private bound or proof was submitted to a search engine or review service.

1. Ordinary web search used “Maker-Breaker degree game”, “Beck”, “Open Problem 16.1”, “regular graphs” and “Székely”, including a seven-day filter.
2. Extended web search with long results combined the same problem terms with “Chen Yang”, “December 2026”, and date filters after 21 August and after 19 December. The relevant results included the three August preprints and Beck's text.
3. For Székely I checked the public degree-game and “Problem 1” wording, then ran extended searches using the published title with “Finite and Infinite Sets”, “679” and “1985”. These led to bibliography entries and the author's publication list.
4. A second search the same day covered arXiv listings for Maker–Breaker, degree, positional, Chooser–Picker and discrepancy games, citations of the August preprints in OpenAlex, file names in 97 public GitHub collections of AI-written proofs, and GitHub code, issue and commit search. The nearest item treats only the Petersen graph.

We are not aware of an earlier answer to Beck's last question in the material examined. Coverage of unindexed manuscripts, recent revisions outside those results and private work is unchecked.
