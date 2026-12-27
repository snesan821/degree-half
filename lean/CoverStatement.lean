import Statement
import Half.CoverBound
import Half.PlaneLog
import Half.Finish
import Half.LogRank
import Half.Net

/-!
# Lower bounds for Maker: the logarithm is needed when the rank is large

`log_rank` and `plane_sharp` are Theorem 17 of the paper. The method is that of Beck,
Combinatorial Games: Tic-Tac-Toe Theory, Theorem 16.4. The game and the notions `degree`,
`KeepsLead`, `ForcesLead`, `boardBound` are those of `Statement.lean`. A board is a map `H` from
labels (the moves) to sets of vertices. The file states nine theorems. The letters are used only
here, and the paper does not use A, B, H and I.

* `covering_code`, `large_lead` (A, B): boards from covering codes, lead `d - 2R`.
* `lead_at_end`: if Breaker cannot keep every lead at most `k`, Maker finishes with `k + 1`.
* `few_common` (D): Beck's bound with free parameters.
* `log_rank` (G): its explicit form, a lead above `√(d log r) / 4`.
* `affine_plane`, `plane_sharp` (E, F): the affine plane of prime order, both bounds.
* `net_bounds`, `net_sharp` (H, I): the plane with a given set of slopes, both bounds.

For A and B: the vertices are words of length `d` over `{false, true}`. A code is a finite set
`C` of words. It has covering radius at most `R` if every word differs from some code word in at
most `R` positions. The board has the `2 d` labels `(i, b)`. The label `(i, b)` contains the code
words with entry `b` at position `i`. So every code word lies in exactly `d` labels, and a word
outside the code lies in none.
-/

namespace DegreeGame
open Finset

private lemma of_forces' {E : Type} [DecidableEq E] {C : Finset E → Finset E → Prop}
    {F M B : Finset E} (h : Half.Forces C F M B) : MakerForces C F M B := by
  induction h with
  | done win => exact .finished win
  | play e he _ ih => exact .move e he ih

/-- **Theorem A.** If the code `C` has covering radius at most `R`, then on its board Maker,
moving first, can finish with a lead of at least `d - 2 R` at some vertex. Every code word
lies in exactly `d` labels. -/
theorem covering_code (d R : ℕ) (C : Finset (Fin d → Bool))
    (cover : ∀ y : Fin d → Bool, ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R) :
    (∀ c ∈ C, degree (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ c = d) ∧
    (∀ c ∉ C, degree (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ c = 0) ∧
    ForcesLead (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ
      ((d : ℝ) - 2 * R) := by
  refine ⟨fun c hc => Half.Root.cface_degree C hc,
    fun c hc => Half.Root.cface_outside C hc univ, ?_⟩
  refine of_forces' ((Half.Root.cover_force C R cover).weaken ?_)
  rintro M B ⟨c,-,sum,few⟩
  refine ⟨c,?_⟩
  have s : (Half.degree (Half.Root.cface C) M c : ℝ) + Half.degree (Half.Root.cface C) B c = d := by
    exact_mod_cast sum
  have f : (Half.degree (Half.Root.cface C) B c : ℝ) ≤ R := by exact_mod_cast few
  change (d : ℝ) - 2 * R ≤ (Half.degree (Half.Root.cface C) M c : ℝ) -
    Half.degree (Half.Root.cface C) B c
  linarith

/-- The number of words of length `d` with at most `R` entries `true`. This is the sum of the
binomial coefficients `d.choose k` over `k ≤ R`. -/
def ballSize (d R : ℕ) : ℕ :=
  (univ.filter fun y : Fin d → Bool => (univ.filter fun i => y i = true).card ≤ R).card

/-- **Theorem B.** Let `d ≥ 1` and `d 2^d ≤ n · ballSize d R`. Then there is a code `C` with at
most `n` words on whose board Maker can finish with a lead of at least `d - 2 R` at some vertex.
The board has at most `n` vertices of positive degree, all of degree `d`, and `2 d` labels, so
its rank is at most `n`. -/
theorem large_lead (d R n : ℕ) (hd : 1 ≤ d) (h : d * 2^d ≤ n * ballSize d R) :
    ∃ C : Finset (Fin d → Bool), C.card ≤ n ∧
      (∀ c ∈ C, degree (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ c = d) ∧
      (∀ c ∉ C, degree (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ c = 0) ∧
      ForcesLead (fun a : Fin d × Bool => C.filter fun x => x a.1 = a.2) univ
        ((d : ℝ) - 2 * R) := by
  obtain ⟨C,hC,cover⟩ := Half.Root.cover_exists (d:=d) R n (Half.Root.cover_hyp hd h)
  exact ⟨C,hC,covering_code d R C cover⟩

private lemma to_keeps' {E : Type} [DecidableEq E] {C : Finset E → Finset E → Finset E → Prop}
    {F M B : Finset E} (h : BreakerKeeps C F M B) : Half.Keeps C F M B := by
  induction h with
  | intro now R legal _ ih => exact .intro now R legal ih

private lemma of_keeps' {E : Type} [DecidableEq E] {C : Finset E → Finset E → Finset E → Prop}
    {F M B : Finset E} (h : Half.Keeps C F M B) : BreakerKeeps C F M B := by
  induction h with
  | intro now R legal _ ih => exact .intro now R legal ih

/-- **From a lead after some round to a lead at the end.** On every board: if Breaker cannot
keep every lead at most `k` after every round, then Maker can finish with a lead of at least
`k + 1` at some vertex. She reaches such a lead and then plays at that vertex while she can. -/
theorem lead_at_end {V E : Type} [DecidableEq V] [DecidableEq E] (H : E → Finset V)
    (X : Finset E) (k : ℕ) (h : ¬ KeepsLead H X k) : ForcesLead H X ((k : ℝ) + 1) :=
  of_forces' (Half.finish_lead H X k fun hk => h (of_keeps' hk))

/-- **Theorem D (Beck's bound, Tic-Tac-Toe Theory, Theorem 16.4, for the lead after a round).**
Every vertex lies in exactly `d` labels, every label has at least `r` vertices, and two different
labels have at most `lam` common vertices. If for some `0 < ε < 1`

  `(1 + ε)^k * (ε^2 * lam * d / (2 r) + (1 - ε^2)^((d - k)/2)) < 1`

(the exponent `(d - k)/2` is rounded down), then Breaker cannot keep every lead at most `k` after
every round. For a simple graph `r = 2` and `lam = 1`. For the points and lines of an affine
plane of order `q`, with the points as labels, `d = q`, `r = q + 1` and `lam = 1`. -/
theorem few_common (d r lam k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (V E : Type) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (X : Finset E) (deg : ∀ v, degree H X v = d)
    (rank : ∀ e ∈ X, r ≤ (H e).card)
    (pair : ∀ e ∈ X, ∀ f ∈ X, e ≠ f → (H e ∩ H f).card ≤ lam) (hr : 0 < r)
    (key : (1+ε)^k * (ε^2 * lam * d / (2*r) + (1-ε^2)^((d-k)/2)) < 1) :
    ¬ KeepsLead H X k := fun h =>
  Half.Root.Expo.no_keep d r lam k ε h0 h1 H X deg rank pair hr key (to_keeps' h)

/-- **Theorem G (Beck's bound in explicit form).** Every vertex lies in exactly `d` labels, every
label has at least `r` vertices, and two different labels have at most one common vertex. If
`r ≥ 200000` and `log r ≤ d / 100`, Maker can finish with a lead of at least
`⌊√(d log r) / 4⌋ + 1`, which is more than `√(d log r) / 4`. -/
theorem log_rank (d r : ℕ) (big : 200000 ≤ r) (small : Real.log r ≤ (d : ℝ) / 100)
    (V E : Type) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq E]
    (H : E → Finset V) (X : Finset E) (deg : ∀ v, degree H X v = d)
    (rank : ∀ e ∈ X, r ≤ (H e).card)
    (pair : ∀ e ∈ X, ∀ f ∈ X, e ≠ f → (H e ∩ H f).card ≤ 1) :
    ForcesLead H X ((⌊√(d * Real.log r) / 4⌋₊ : ℝ) + 1) :=
  lead_at_end H X _ fun h =>
    Half.Root.Expo.no_keep_log d r big small H X deg rank pair (to_keeps' h)

/-- The affine plane over the integers modulo a prime `p` as a board. The labels are the points
`(x, y)` and the vertices are the lines: `Sum.inl (m, b)` is the line `y = m x + b` and
`Sum.inr c` is the line `x = c`. `planeBoard p (x, y)` is the set of the lines through `(x, y)`. -/
def planeBoard (p : ℕ) [Fact p.Prime] (a : ZMod p × ZMod p) :
    Finset ((ZMod p × ZMod p) ⊕ ZMod p) :=
  (univ.image fun m : ZMod p => Sum.inl (m,a.2 - m * a.1)) ∪ {Sum.inr a.1}

/-- **Theorem E (the plane).** On the board of the affine plane of prime order `p` every vertex
lies in exactly `p` labels and every label has `p + 1` vertices. Breaker can keep every lead at
most `boardBound (p + 1) p` (Theorem 2 of the paper), and he cannot keep every lead at most `k`
as soon as `(1 + ε)^k (ε^2 p / (2 (p + 1)) + (1 - ε^2)^((p - k)/2)) < 1` for some `0 < ε < 1`. -/
theorem affine_plane (p : ℕ) [Fact p.Prime] (k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (key : (1+ε)^k * (ε^2 * p / (2*(p+1)) + (1-ε^2)^((p-k)/2)) < 1) :
    (∀ v, degree (planeBoard p) univ v = p) ∧ (∀ a, (planeBoard p a).card = p + 1) ∧
    ¬ KeepsLead (planeBoard p) univ k ∧
    KeepsLead (planeBoard p) univ (boardBound (p + 1) p) := by
  refine ⟨Half.Root.Plane.degree_line p,Half.Root.Plane.card_through p,
    fun h => Half.Root.Plane.plane_no_keep p k ε h0 h1 key (to_keeps' h),?_⟩
  have two := (Fact.out : p.Prime).two_le
  exact board_lead (p+1) p (by omega) _ _ (planeBoard p) univ
    (fun e _ => (Half.Root.Plane.card_through p e).le)
    (fun v => (Half.Root.Plane.degree_line p v).le)

private lemma breaker_weaken {E : Type} [DecidableEq E]
    {C C' : Finset E → Finset E → Finset E → Prop} {F M B : Finset E}
    (h : BreakerKeeps C F M B) (weak : ∀ F M B, C F M B → C' F M B) : BreakerKeeps C' F M B := by
  induction h with
  | intro now R legal _ ih => exact .intro (weak _ _ _ now) R legal ih

private lemma keeps_mono {V E : Type} [DecidableEq V] [DecidableEq E] {H : E → Finset V}
    {X : Finset E} {w w' : ℝ} (h : KeepsLead H X w) (le : w ≤ w') : KeepsLead H X w' :=
  breaker_weaken h fun _ _ _ k v => (k v).trans le

/-- **Theorem F (the logarithm is needed when the rank is about the degree).** On the board of
the affine plane of prime order `p ≥ 200000` every vertex lies in `p` labels and every label has
`p + 1` vertices (Theorem E). Maker can finish with a lead of at least `⌊√(p log p) / 4⌋ + 1`,
which is more than `√(p log p) / 4`. Breaker can keep every lead at most `31.2 √(p log (p^2))`
after every round. -/
theorem plane_sharp (p : ℕ) [Fact p.Prime] (big : 200000 ≤ p) :
    ForcesLead (planeBoard p) univ ((⌊√(p * Real.log p) / 4⌋₊ : ℝ) + 1) ∧
    KeepsLead (planeBoard p) univ (31.2 * √(p * Real.log ((p:ℝ) * p))) := by
  refine ⟨lead_at_end _ _ _ fun h => Half.Root.Plane.plane_log p big (to_keeps' h),?_⟩
  have up := board_lead (p+1) p (by omega) _ _ (planeBoard p) univ
    (fun e _ => (Half.Root.Plane.card_through p e).le)
    (fun v => (Half.Root.Plane.degree_line p v).le)
  refine keeps_mono up ((boardBound_le (p+1) p (by omega) (by omega)).trans (le_of_eq ?_))
  push_cast
  ring_nf

/-- A net as a board. The labels are the points `(x, y)` of the plane over the integers modulo a
prime `p`. The vertices are the lines `y = m x + b` with slope `m` in the set `S`, written as
pairs `(m, b)`. `netBoard p S (x, y)` is the set of these lines through `(x, y)`. For two slopes
this is the row-column game on a `p` by `p` board, that is, the degree game on `K_{p,p}`. -/
def netBoard (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (a : ZMod p × ZMod p) :
    Finset ({m : ZMod p // m ∈ S} × ZMod p) :=
  univ.image fun m : {m : ZMod p // m ∈ S} => (m,a.2 - m.1 * a.1)

/-- **Theorem H (nets, free parameters).** On the net with `|S| ≥ 2` slopes every vertex lies in
exactly `p` labels and every label has `|S|` vertices. Breaker can keep every lead at most
`boardBound |S| p`. If `(1 + ε)^k (ε^2 p / (2 |S|) + (1 - ε^2)^((p - k)/2)) < 1` for some
`0 < ε < 1`, Maker can finish with a lead of at least `k + 1`. -/
theorem net_bounds (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (hS : 2 ≤ S.card)
    (k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (key : (1+ε)^k * (ε^2 * p / (2*S.card) + (1-ε^2)^((p-k)/2)) < 1) :
    (∀ v, degree (netBoard p S) univ v = p) ∧ (∀ a, (netBoard p S a).card = S.card) ∧
    ForcesLead (netBoard p S) univ ((k : ℝ) + 1) ∧
    KeepsLead (netBoard p S) univ (boardBound S.card p) := by
  refine ⟨Half.Root.Net.degree_line p S,Half.Root.Net.card_through p S,
    lead_at_end _ _ _ fun h =>
      Half.Root.Net.net_no_keep p S (by omega) k ε h0 h1 key (to_keeps' h),?_⟩
  exact board_lead S.card p hS _ _ (netBoard p S) univ
    (fun e _ => (Half.Root.Net.card_through p S e).le)
    (fun v => (Half.Root.Net.degree_line p S v).le)

/-- **Theorem I (nets with many slopes).** If `|S| ≥ 200000` and `log |S| ≤ p / 100`, then on the
net Maker can finish with a lead of at least `⌊√(p log |S|) / 4⌋ + 1`, and Breaker can keep every
lead at most `31.2 √(p log ((|S| - 1) p))`. -/
theorem net_sharp (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (big : 200000 ≤ S.card)
    (small : Real.log S.card ≤ (p : ℝ) / 100) :
    ForcesLead (netBoard p S) univ ((⌊√(p * Real.log S.card) / 4⌋₊ : ℝ) + 1) ∧
    KeepsLead (netBoard p S) univ (31.2 * √(p * Real.log (((S.card : ℝ) - 1) * p))) := by
  refine ⟨lead_at_end _ _ _ fun h => Half.Root.Net.net_log p S big small (to_keeps' h),?_⟩
  have two := (Fact.out : p.Prime).two_le
  have up := board_lead S.card p (by omega) _ _ (netBoard p S) univ
    (fun e _ => (Half.Root.Net.card_through p S e).le)
    (fun v => (Half.Root.Net.degree_line p S v).le)
  exact keeps_mono up (boardBound_le S.card p (by omega) two)

end DegreeGame

#print axioms DegreeGame.covering_code
#print axioms DegreeGame.large_lead
#print axioms DegreeGame.lead_at_end
#print axioms DegreeGame.few_common
#print axioms DegreeGame.log_rank
#print axioms DegreeGame.affine_plane
#print axioms DegreeGame.plane_sharp
#print axioms DegreeGame.net_bounds
#print axioms DegreeGame.net_sharp
