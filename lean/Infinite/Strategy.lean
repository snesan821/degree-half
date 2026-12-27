import Infinite.Compact

/-! From safe positions to a strategy, and how Breaker finishes every star. -/

namespace Infinite
open Finset
open scoped Classical
noncomputable section
variable {V E : Type}

/-! ## Plays

Maker's moves are `a 0, a 1, ...`. A strategy `σ` for Breaker sees her moves so far. His own
earlier replies are determined by them. -/

/-- Maker's labels after `n` rounds -/
def makerSet (a : ℕ → E) (n : ℕ) : Set E := {e | ∃ k < n, a k = e}

/-- Breaker's reply in round `k`, counted from `0` -/
def reply (σ : List E → Option E) (a : ℕ → E) (k : ℕ) : Option E := σ ((List.range (k+1)).map a)

/-- Breaker's labels after `n` rounds -/
def breakerSet (σ : List E → Option E) (a : ℕ → E) (n : ℕ) : Set E := {f | ∃ k < n, reply σ a k = some f}

/-- In the first `n` rounds Maker took free labels. -/
def MakerLegal (σ : List E → Option E) (a : ℕ → E) (n : ℕ) : Prop :=
  ∀ k < n, a k ∉ makerSet a k ∧ a k ∉ breakerSet σ a k

/-- In the first `n` rounds Breaker took one free label each time, unless none was left. -/
def BreakerLegal (σ : List E → Option E) (a : ℕ → E) (n : ℕ) : Prop :=
  ∀ k < n, (∃ f, reply σ a k = some f ∧ f ∉ makerSet a (k+1) ∧ f ∉ breakerSet σ a k) ∨
    (reply σ a k = none ∧ ∀ f, f ∈ makerSet a (k+1) ∨ f ∈ breakerSet σ a k)

lemma makerSet_succ (a : ℕ → E) (n : ℕ) : makerSet a (n+1) = insert (a n) (makerSet a n) := by
  ext e
  simp only [makerSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Nat.lt_succ_iff_lt_or_eq]
  grind

lemma breakerSet_succ (σ : List E → Option E) (a : ℕ → E) (n : ℕ) :
    breakerSet σ a (n+1) = add (breakerSet σ a n) (reply σ a n) := by
  ext e
  simp only [breakerSet, mem_add, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  grind

/-! ## Positions with ignored attacks -/

/-- `M`, `B` are the real sets. `I` are the attacks that Breaker ignored, and `D` is his set
in the position that he imagines, where the labels of `I` were not taken by Maker. -/
structure St (E : Type) where
  M : Set E
  B : Set E
  D : Set E
  I : Finset E

variable {star : V → Finset E} {w : ℝ}

structure Inv (star : V → Finset E) (w : ℝ) (s : St E) : Prop where
  safe : ∀ S, Safe star w S (s.M \ s.I) s.D
  im : ∀ e ∈ s.I, e ∈ s.M
  bd : s.B ⊆ s.D
  db : ∀ e ∈ s.D, e ∈ s.B ∨ e ∈ s.I
  disj : ∀ e ∈ s.M, e ∉ s.B
  apart : ∀ v, ∀ e ∈ s.I, ∀ f ∈ s.I, e ∈ star v → f ∈ star v → e = f

/-- The real lead exceeds the imagined one by at most two, and not at all without ignored attacks. -/
lemma Inv.lead {s : St E} (h : Inv star w s) (v : V) :
    (cnt star s.M v : ℝ) - cnt star s.B v ≤ w + 2 ∧
    (s.I = ∅ → (cnt star s.M v : ℝ) - cnt star s.B v ≤ w) := by
  have k := (h.safe {v}).lead v (mem_singleton_self v)
  let J := (star v).filter (· ∈ s.I)
  have one : J.card ≤ 1 := card_le_one.mpr fun e he f hf => by
    obtain ⟨a, b⟩ := mem_filter.mp he
    obtain ⟨c, d⟩ := mem_filter.mp hf
    exact h.apart v e b f d a c
  have m : cnt star s.M v ≤ cnt star (s.M \ s.I) v + J.card := by
    refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, J, Set.mem_sdiff, mem_coe] at he ⊢
    tauto
  have b : cnt star s.D v ≤ cnt star s.B v + J.card := by
    refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, J] at he ⊢
    have := h.db e he.2
    tauto
  have m' : (cnt star s.M v : ℝ) ≤ cnt star (s.M \ s.I) v + J.card := by exact_mod_cast m
  have b' : (cnt star s.D v : ℝ) ≤ cnt star s.B v + J.card := by exact_mod_cast b
  constructor
  · have one' : (J.card : ℝ) ≤ 1 := by exact_mod_cast one
    linarith
  · intro z
    have : J.card = 0 := by simp [J, z]
    rw [this] at m' b'
    push_cast at m' b'
    linarith

/-- `r` is a free label, the first in the order given by `enc`, or a pass if none is free. -/
def First (enc : E → ℕ) (free : Set E) (r : Option E) : Prop :=
  (∃ f, r = some f ∧ f ∈ free ∧ ∀ g ∈ free, enc f ≤ enc g) ∨ (r = none ∧ free = ∅)

lemma exists_first (enc : E → ℕ) (free : Set E) : ∃ r, First enc free r := by
  rcases free.eq_empty_or_nonempty with h | h
  · exact ⟨none, .inr ⟨rfl, h⟩⟩
  · obtain ⟨f, hf, k⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ free) enc h
    refine ⟨some f, .inl ⟨f, rfl, hf, fun g hg => ?_⟩⟩
    rcases le_total (enc f) (enc g) with l | l
    · exact l
    · exact k hg l

/-- `r` is a legal reply when `free` is the set of free labels. -/
def Legal (free : Set E) (r : Option E) : Prop :=
  (∃ f, r = some f ∧ f ∈ free) ∨ (r = none ∧ free = ∅)

lemma First.legal {enc : E → ℕ} {free : Set E} {r : Option E} (h : First enc free r) : Legal free r :=
  h.imp (fun ⟨f, a, b, _⟩ => ⟨f, a, b⟩) id

/-- the free labels after Maker took `e` -/
def left (s : St E) (e : E) : Set E := {f | f ∉ insert e s.M ∧ f ∉ s.B}

def Far (star : V → Finset E) (I : Finset E) (e : E) : Prop := ∀ v, ∀ f ∈ I, f ∈ star v → e ∉ star v

lemma legal_free {s : St E} {e f : E} {r : Option E} (h : Legal (left s e) r) (k : r = some f) :
    f ∉ insert e s.M ∧ f ∉ s.B := by
  rcases h with ⟨g, a, b⟩ | ⟨a, _⟩
  · have : g = f := Option.some.inj (a.symm.trans k)
    exact this ▸ b
  · simp [a] at k

/-- Breaker answers the attack `e` as in the imagined position. -/
lemma follow {s : St E} (h : Inv star w s) {e : E} (hm : e ∉ s.M) (hb : e ∉ s.B) :
    ∃ r D, Legal (left s e) r ∧ Inv star w ⟨insert e s.M, add s.B r, D, s.I⟩ := by
  have hi : e ∉ s.I := fun k => hm (h.im e k)
  have hd : e ∉ s.D := fun k => (h.db e k).elim hb hi
  obtain ⟨q, lq, sq⟩ := common h.safe (fun k => hm k.1) hd
  -- the real reply is the imagined one if that label is really free, else any free label
  obtain ⟨r, lr, qr⟩ : ∃ r, Legal (left s e) r ∧ ∀ f, q = some f → r = some f ∨ f ∈ s.I := by
    by_cases k : ∃ f, q = some f ∧ f ∉ s.I
    · obtain ⟨f, hf, nf⟩ := k
      obtain ⟨x, y, z⟩ := lq f hf
      refine ⟨q, .inl ⟨f, hf, ?_, fun t => z (h.bd t)⟩, fun g hg => .inl hg⟩
      rintro (t | t)
      · exact x t
      · exact y ⟨t, nf⟩
    · obtain ⟨r, hr⟩ := exists_first (fun _ => 0) (left s e)
      exact ⟨r, hr.legal, fun f hf => .inr (by_contra fun t => k ⟨f, hf, t⟩)⟩
  refine ⟨r, add (add s.D q) r, lr, ⟨fun S => ?_, fun f hf => .inr (h.im f hf), ?_, ?_, ?_, h.apart⟩⟩
  · refine (sq S).mono (fun f _ => ?_) (fun f _ k => .inl k)
    simp only [Set.mem_sdiff, Set.mem_insert_iff, mem_coe]
    constructor
    · tauto
    · rintro (rfl | k)
      · exact ⟨.inl rfl, hi⟩
      · tauto
  · rintro f (k | k)
    · exact .inl (.inl (h.bd k))
    · exact .inr k
  · rintro f ((k | k) | k)
    · exact (h.db f k).imp .inl id
    · exact (qr f k).imp .inr id
    · exact .inl (.inr k)
  · rintro f k (t | t)
    · rcases k with rfl | k
      · exact hb t
      · exact h.disj f k t
    · exact (legal_free lr t).1 k

/-- Breaker ignores the attack `e` and takes a label of his choice. -/
lemma ignore {s : St E} (h : Inv star w s) {e : E} (hm : e ∉ s.M) (hb : e ∉ s.B)
    (far : Far star s.I e) {r : Option E} (lr : Legal (left s e) r) :
    Inv star w ⟨insert e s.M, add s.B r, add s.D r, insert e s.I⟩ := by
  refine ⟨fun S => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h.safe S).mono (fun f _ => ?_) (fun f _ k => .inl k)
    simp only [Set.mem_sdiff, Set.mem_insert_iff, coe_insert, mem_coe]
    have : f = e → f ∉ s.M := by rintro rfl; exact hm
    tauto
  · intro f hf
    exact (mem_insert.mp hf).imp id (h.im f)
  · exact fun f k => k.imp (@h.bd f) id
  · rintro f (k | k)
    · exact (h.db f k).imp .inl (mem_insert_of_mem ·)
    · exact .inl (.inr k)
  · rintro f k (t | t)
    · rcases k with rfl | k
      · exact hb t
      · exact h.disj f k t
    · exact (legal_free lr t).1 k
  · intro v f hf g hg fv gv
    rcases mem_insert.mp hf with rfl | hf' <;> rcases mem_insert.mp hg with rfl | hg'
    · rfl
    · exact absurd fv (far v g hg' gv)
    · exact absurd gv (far v f hf' fv)
    · exact h.apart v f hf' g hg' fv gv

/-- What one round does. With `lazy` Breaker ignores every attack far from the ignored ones. -/
structure Round (star : V → Finset E) (w : ℝ) (enc : E → ℕ) (lazy : Prop)
    (s : St E) (e : E) (r : Option E) (t : St E) : Prop where
  m : t.M = insert e s.M
  b : t.B = add s.B r
  legal : Legal (left s e) r
  inv : Inv star w t
  near : ¬ (lazy ∧ Far star s.I e) → t.I = s.I
  far : lazy ∧ Far star s.I e → t.I = insert e s.I ∧ First enc (left s e) r

lemma round (enc : E → ℕ) (lazy : Prop) {s : St E} (h : Inv star w s) {e : E}
    (hm : e ∉ s.M) (hb : e ∉ s.B) : ∃ x : Option E × St E, Round star w enc lazy s e x.1 x.2 := by
  by_cases k : lazy ∧ Far star s.I e
  · obtain ⟨r, hr⟩ := exists_first enc (left s e)
    exact ⟨(r, _), rfl, rfl, hr.legal, ignore h hm hb k.2 hr.legal, fun t => absurd k t, fun _ => ⟨rfl, hr⟩⟩
  · obtain ⟨r, D, lr, i⟩ := follow h hm hb
    exact ⟨(r, _), rfl, rfl, lr, i, fun _ => rfl, fun t => absurd t k⟩

/-- A strategy, with the memory `s n` along every legal play. -/
theorem strategy (enc : E → ℕ) (lazy : Prop) (h : Inv star w ⟨∅, ∅, ∅, ∅⟩) :
    ∃ σ : List E → Option E, ∀ a : ℕ → E, ∃ s : ℕ → St E, (s 0).I = ∅ ∧ ∀ n, MakerLegal σ a n →
      (s n).M = makerSet a n ∧ (s n).B = breakerSet σ a n ∧ Inv star w (s n) ∧ BreakerLegal σ a n ∧
      ∀ k < n, Round star w enc lazy (s k) (a k) (reply σ a k) (s (k+1)) := by
  have ex (s : St E) (e : E) : ∃ x : Option E × St E, Inv star w s → e ∉ s.M → e ∉ s.B →
      Round star w enc lazy s e x.1 x.2 := by
    by_cases k : Inv star w s ∧ e ∉ s.M ∧ e ∉ s.B
    · obtain ⟨x, hx⟩ := round enc lazy k.1 k.2.1 k.2.2
      exact ⟨x, fun _ _ _ => hx⟩
    · exact ⟨(none, s), fun a b c => absurd ⟨a, b, c⟩ k⟩
  choose step hstep using ex
  let go : Option E × St E → E → Option E × St E := fun x e => step x.2 e
  let start : Option E × St E := (none, ⟨∅, ∅, ∅, ∅⟩)
  let σ : List E → Option E := fun l => (l.foldl go start).1
  refine ⟨σ, fun a => ?_⟩
  let s (n : ℕ) : St E := (((List.range n).map a).foldl go start).2
  have both (n : ℕ) : ((List.range (n+1)).map a).foldl go start = step (s n) (a n) := by
    rw [List.range_succ, List.map_append, List.foldl_append]; rfl
  have next (n : ℕ) : s (n+1) = (step (s n) (a n)).2 := congrArg Prod.snd (both n)
  have ans (n : ℕ) : reply σ a n = (step (s n) (a n)).1 := congrArg Prod.fst (both n)
  refine ⟨s, rfl, fun n => ?_⟩
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_, h, fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · ext e; simp [s, start, makerSet]
    · ext e; simp [s, start, breakerSet]
  | succ n ih =>
    intro legal
    obtain ⟨m, b, inv, bl, rounds⟩ := ih fun k hk => legal k (hk.trans n.lt_succ_self)
    obtain ⟨x, y⟩ := legal n n.lt_succ_self
    have k := hstep (s n) (a n) inv (m ▸ x) (b ▸ y)
    rw [← next, ← ans] at k
    refine ⟨by rw [k.m, m, makerSet_succ], by rw [k.b, b, breakerSet_succ], k.inv, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact bl j hj
      · have l := k.legal
        unfold left at l
        rw [m, b, ← makerSet_succ] at l
        refine l.imp id fun ⟨p, q⟩ => ⟨p, fun f => ?_⟩
        by_contra! t
        exact Set.eq_empty_iff_forall_notMem.mp q f t
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact rounds j hj
      · exact k

/-- With the lazy strategy every label is taken during an infinite play. -/
theorem exhausts {enc : E → ℕ} (henc : Function.Injective enc) {σ : List E → Option E} {a : ℕ → E}
    {s : ℕ → St E} (ends : ∀ e, {v | e ∈ star v}.Finite)
    (h : ∀ n, (s n).M = makerSet a n ∧ (s n).B = breakerSet σ a n ∧
      Round star w enc True (s n) (a n) (reply σ a n) (s (n+1)))
    (legal : ∀ n, MakerLegal σ a n) (g : E) : ∃ n, g ∈ makerSet a n ∨ g ∈ breakerSet σ a n := by
  by_contra! never
  have mono {i j : ℕ} (l : i ≤ j) {e : E} (k : e ∈ breakerSet σ a i) : e ∈ breakerSet σ a j :=
    let ⟨t, x, y⟩ := k; ⟨t, x.trans_le l, y⟩
  have inj : Function.Injective a := by
    have lt {i j : ℕ} (l : i < j) (k : a i = a j) : False :=
      (legal (j+1) j j.lt_succ_self).1 ⟨i, l, k⟩
    intro i j k
    rcases lt_trichotomy i j with l | l | l
    · exact (lt l k).elim
    · exact l
    · exact (lt l k.symm).elim
  let Lazy : Set ℕ := {n | Far star (s n).I (a n)}
  -- in a lazy round Breaker takes a label before `g`
  have before (n : ℕ) (k : n ∈ Lazy) : ∃ f, reply σ a n = some f ∧ enc f ≤ enc g := by
    have gl : g ∈ left (s n) (a n) := by
      unfold left
      rw [(h n).1, (h n).2.1, ← makerSet_succ]
      exact ⟨(never (n+1)).1, (never n).2⟩
    rcases ((h n).2.2.far ⟨trivial, k⟩).2 with ⟨f, x, _, y⟩ | ⟨_, x⟩
    · exact ⟨f, x, y g gl⟩
    · exact absurd gl (x ▸ Set.notMem_empty g)
  have : Nonempty E := ⟨g⟩
  choose! f hf le using before
  have fin : Lazy.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_Iic (enc g)).subset (t := (enc ∘ f) '' Lazy) ?_) ?_
    · rintro _ ⟨n, k, rfl⟩; exact le n k
    · have lt {i j : ℕ} (hi : i ∈ Lazy) (hj : j ∈ Lazy) (l : i < j) (k : f i = f j) : False := by
        have fr := (legal_free (h j).2.2.legal (hf j hj)).2
        rw [(h j).2.1] at fr
        exact fr (k ▸ ⟨i, l, hf i hi⟩)
      intro i hi j hj k
      have k := henc k
      rcases lt_trichotomy i j with l | l | l
      · exact (lt hi hj l k).elim
      · exact l
      · exact (lt hj hi l k.symm).elim
  -- so from some round on every attack is near a fixed finite set
  obtain ⟨N, hN⟩ := fin.bddAbove
  have late {n : ℕ} (l : N < n) : ¬ Far star (s n).I (a n) := fun k => absurd (hN k) (not_le.mpr l)
  have fixed (n : ℕ) : (s (N+1+n)).I = (s (N+1)).I := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      exact (h (N+1+n)).2.2.near fun k => late (by omega) k.2
  have nearSet : {e | ¬ Far star (s (N+1)).I e}.Finite := by
    refine ((s (N+1)).I.finite_toSet.biUnion fun e _ => (ends e).biUnion fun v _ =>
      (star v).finite_toSet).subset fun e he => ?_
    unfold Far at he
    push Not at he
    obtain ⟨v, x, hx, xv, ev⟩ := he
    simp only [Set.mem_iUnion]
    exact ⟨x, hx, v, xv, ev⟩
  refine Set.infinite_univ (α := ℕ) (Set.Finite.of_finite_image (f := fun n => a (N+1+n))
    (nearSet.subset ?_) ?_)
  · rintro _ ⟨n, _, rfl⟩
    have := late (n := N+1+n) (by omega)
    rwa [fixed] at this
  · intro i _ j _ k
    have := inj k
    omega

end
end Infinite
