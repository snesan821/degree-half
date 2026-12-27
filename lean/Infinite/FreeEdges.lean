import Infinite.InfiniteGraph

/-! Theorem 18(d) for short plays. Maker can gain one edge by leaving edges free. On infinitely many disjoint copies of `K₄`
she prevents Breaker from having an edge at every vertex after infinitely many rounds. -/

namespace Infinite
open scoped Classical
noncomputable section

section general
variable {V : Type} {G : SimpleGraph V} {E : Type} {σ : List E → Option E}

lemma reply_congr {a b : ℕ → E} {k : ℕ} (h : ∀ j ≤ k, a j = b j) : reply σ a k = reply σ b k := by
  unfold reply
  congr 1
  exact List.map_congr_left fun j hj => h j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))

lemma makerSet_congr {a b : ℕ → E} {n : ℕ} (h : ∀ j < n, a j = b j) : makerSet a n = makerSet b n := by
  ext e
  exact exists_congr fun k => and_congr_right fun hk => by rw [h k hk]

lemma breakerSet_congr {a b : ℕ → E} {n : ℕ} (h : ∀ j < n, a j = b j) :
    breakerSet σ a n = breakerSet σ b n := by
  ext e
  exact exists_congr fun k => and_congr_right fun hk => by
    rw [reply_congr fun j hj => h j (hj.trans_lt hk)]

lemma legal_congr {a b : ℕ → E} {n : ℕ} (h : ∀ j < n, a j = b j) (l : MakerLegal σ a n) :
    MakerLegal σ b n := fun k hk => by
  have t : ∀ j < k, a j = b j := fun j hj => h j (hj.trans hk)
  rw [← h k hk, ← makerSet_congr t, ← breakerSet_congr t]
  exact l k hk

/-- one more legal move of Maker -/
lemma extend {a : ℕ → E} {n : ℕ} (l : MakerLegal σ a n) {e : E} (hm : e ∉ makerSet a n)
    (hb : e ∉ breakerSet σ a n) :
    MakerLegal σ (Function.update a n e) (n+1) ∧ ∀ j < n, a j = Function.update a n e j := by
  have t : ∀ j < n, a j = Function.update a n e j := fun j hj => by
    rw [Function.update_of_ne hj.ne]
  refine ⟨fun k hk => ?_, t⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact legal_congr t l k hk
  · rw [← makerSet_congr t, ← breakerSet_congr t, Function.update_self]
    exact ⟨hm, hb⟩

lemma finite_taken (a : ℕ → E) (n : ℕ) : (makerSet a n ∪ breakerSet σ a n).Finite := by
  induction n with
  | zero => simp [makerSet, breakerSet]
  | succ n ih =>
    rw [makerSet_succ, breakerSet_succ]
    have : {f | reply σ a n = some f}.Finite :=
      Set.Subsingleton.finite fun x hx y hy => Option.some.inj (hx.symm.trans hy)
    refine ((ih.insert (a n)).union this).subset ?_
    rintro e ((h | h) | h | h)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr h

/-- On an infinite board Maker can go on for ever. -/
lemma forever [Infinite E] {a : ℕ → E} {n : ℕ} (l : MakerLegal σ a n) :
    ∃ b : ℕ → E, (∀ j < n, a j = b j) ∧ ∀ m, MakerLegal σ b m := by
  have free (a : ℕ → E) (n : ℕ) : ∃ e, e ∉ makerSet a n ∪ breakerSet σ a n :=
    (finite_taken a n).exists_notMem
  choose e he using free
  let s : ℕ → ℕ → E := fun m => m.rec a fun m p => Function.update p (n+m) (e p (n+m))
  have good (m : ℕ) : MakerLegal σ (s m) (n+m) := by
    induction m with
    | zero => exact l
    | succ m ih => exact (extend ih (fun h => he _ _ (.inl h)) fun h => he _ _ (.inr h)).1
  have stay (m p j : ℕ) (hj : j < n+m) : s m j = s (m+p) j := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [ih]
      have ne : j ≠ n+(m+p) := by omega
      exact (Function.update_of_ne ne _ _).symm
  refine ⟨fun j => s (j+1) j, fun j hj => ?_, fun m => ?_⟩
  · have := stay 0 (j+1) j (by omega)
    rwa [Nat.zero_add] at this
  · have k : MakerLegal σ (fun j => s (j+1) j) (n+m) := by
      refine legal_congr (fun j hj => ?_) (good m)
      rcases le_total m (j+1) with h | h
      · have := stay m (j+1-m) j hj
        rwa [Nat.add_sub_cancel' h] at this
      · have := stay (j+1) (m-(j+1)) j (by omega)
        rw [Nat.add_sub_cancel' h] at this
        exact this.symm
    exact fun j hj => k j (by omega)

/-- `M` and `B` are the two sets after some `n` rounds against `σ`. -/
def Reach (σ : List E → Option E) (n : ℕ) (M B : Set E) : Prop :=
  ∃ a, MakerLegal σ a n ∧ makerSet a n = M ∧ breakerSet σ a n = B

lemma Reach.step {n : ℕ} {M B : Set E} (h : Reach σ n M B) {e : E} (hm : e ∉ M) (hb : e ∉ B) :
    ∃ r, Reach σ (n+1) (insert e M) (add B r) := by
  obtain ⟨a, l, rfl, rfl⟩ := h
  obtain ⟨k, t⟩ := extend l hm hb
  refine ⟨reply σ (Function.update a n e) n, _, k, ?_, ?_⟩
  · rw [makerSet_succ, Function.update_self, ← makerSet_congr t]
  · rw [breakerSet_succ, ← breakerSet_congr t]

end general

/-! ## Infinitely many copies of `K₄` -/

/-- disjoint copies of `K₄`, one for each natural number -/
def copies : SimpleGraph (ℕ × Fin 4) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- the edge `xy` of copy `i` -/
def edge (i : ℕ) (x y : Fin 4) (h : x ≠ y) : copies.edgeSet := ⟨s((i,x),(i,y)), rfl, h⟩

lemma edge_eq {i j : ℕ} {x y z t : Fin 4} {h : x ≠ y} {k : z ≠ t} :
    edge i x y h = edge j z t k ↔ i = j ∧ (x = z ∧ y = t ∨ x = t ∧ y = z) := by
  rw [Subtype.ext_iff]
  simp only [edge, Sym2.eq_iff, Prod.mk.injEq]
  tauto

lemma mem_edge {i j : ℕ} {x y z : Fin 4} {h : x ≠ y} :
    (j,z) ∈ (edge i x y h).1 ↔ j = i ∧ (z = x ∨ z = y) := by
  simp only [edge, Sym2.mem_iff, Prod.mk.injEq]
  tauto

lemma is_edge (e : copies.edgeSet) : ∃ i x y h, e = edge i x y h := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := v
    obtain ⟨rfl, h⟩ : i = j ∧ x ≠ y := he
    exact ⟨i, x, y, h, rfl⟩

lemma edge_at {e : copies.edgeSet} {i : ℕ} {z : Fin 4} (h : (i,z) ∈ e.1) :
    ∃ y, ∃ k : z ≠ y, e = edge i z y k := by
  obtain ⟨j, x, y, k, rfl⟩ := is_edge e
  obtain ⟨rfl, rfl | rfl⟩ := mem_edge.mp h
  · exact ⟨y, k, rfl⟩
  · exact ⟨x, k.symm, edge_eq.mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩⟩

instance : Infinite copies.edgeSet :=
  Infinite.of_injective (fun i => edge i 0 1 (by decide)) fun _ _ h => (edge_eq.mp h).1

instance (v : ℕ × Fin 4) : Fintype (copies.neighborSet v) :=
  Fintype.ofFinset ((Finset.univ.filter (v.2 ≠ ·)).image (v.1, ·)) fun u => by
    obtain ⟨i, x⟩ := v
    obtain ⟨j, y⟩ := u
    simp [copies]
    tauto

lemma copies_regular : copies.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_ofFinset,
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  exact (by decide : ∀ x : Fin 4, (Finset.univ.filter (x ≠ ·)).card = 3) v.2

variable {σ : List copies.edgeSet → Option copies.edgeSet}

/-- Maker's aim: she plays legally for ever, and if Breaker plays legally then he ends with no edge
at some vertex. -/
def Wins (σ : List copies.edgeSet → Option copies.edgeSet) : Prop :=
  ∃ a, (∀ n, MakerLegal σ a n) ∧ ((∀ n, BreakerLegal σ a n) → ∃ v, deg {e | ∃ n, e ∈ breakerSet σ a n} v = 0)

lemma deg_zero {X : Set copies.edgeSet} {v : ℕ × Fin 4} (h : ∀ e ∈ X, v ∉ e.1) : deg X v = 0 := by
  have : {e | e ∈ X ∧ v ∈ e.1} = ∅ := Set.eq_empty_of_forall_notMem fun e he => h e he.1 he.2
  rw [deg, this, Set.ncard_empty]

/-- A full star of Maker decides the game. -/
lemma won {n : ℕ} {M B : Set copies.edgeSet} (h : Reach σ n M B) {i : ℕ} {z : Fin 4}
    (full : ∀ y, ∀ k : z ≠ y, edge i z y k ∈ M) : Wins σ := by
  obtain ⟨a, l, rfl, rfl⟩ := h
  obtain ⟨b, t, lb⟩ := forever l
  refine ⟨b, lb, fun bl => ⟨(i,z), deg_zero ?_⟩⟩
  rintro e ⟨m, k, hk, r⟩ hz
  obtain ⟨y, ne, rfl⟩ := edge_at hz
  have hm := full y ne
  rw [makerSet_congr t] at hm
  obtain ⟨j, hj, hm⟩ := hm
  rcases bl (k+1) k k.lt_succ_self with ⟨f, x, y1, y2⟩ | ⟨x, _⟩
  · obtain rfl : f = _ := Option.some.inj (x.symm.trans r)
    rcases Nat.lt_or_ge j (k+1) with q | q
    · exact y1 ⟨j, q, hm⟩
    · exact (lb (j+1) j j.lt_succ_self).2 (hm ▸ ⟨k, q, r⟩)
  · simp [x] at r

/-- After her edge `01` in a copy without an edge of Breaker, Maker, again to move, wins there. -/
lemma double {n i : ℕ} {M B : Set copies.edgeSet} (h : Reach σ n M B)
    (one : edge i 0 1 (by decide) ∈ M) (only : ∀ x y k, edge i x y k ∈ M → edge i x y k = edge i 0 1 (by decide))
    (none : ∀ x y k, edge i x y k ∉ B) : Wins σ := by
  have fresh (x y k) (ne : ¬ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0)) : edge i x y k ∉ M := fun q =>
    ne (edge_eq.mp (only x y k q)).2
  obtain ⟨r, h⟩ := h.step (fresh 0 2 (by decide) (by decide)) (none 0 2 (by decide))
  by_cases c : r = some (edge i 0 3 (by decide))
  · obtain ⟨s, h⟩ := h.step (e := edge i 1 2 (by decide))
      (by simp [Set.mem_insert_iff, edge_eq, fresh])
      (by simp [mem_add, none, c, edge_eq])
    by_cases c' : s = some (edge i 1 3 (by decide))
    · obtain ⟨t, h⟩ := h.step (e := edge i 2 3 (by decide))
        (by simp [Set.mem_insert_iff, edge_eq, fresh])
        (by simp [mem_add, none, c, c', edge_eq])
      refine won h (i := i) (z := 2) fun y k => ?_
      fin_cases y <;> simp [Set.mem_insert_iff, edge_eq] at k ⊢
    · obtain ⟨t, h⟩ := h.step (e := edge i 1 3 (by decide))
        (by simp [Set.mem_insert_iff, edge_eq, fresh])
        (by simp [mem_add, none, c, c', edge_eq])
      refine won h (i := i) (z := 1) fun y k => ?_
      have one' : edge i 1 0 (by decide) ∈ M := by
        convert one using 1
        exact edge_eq.mpr ⟨rfl, .inr ⟨rfl, rfl⟩⟩
      fin_cases y <;> simp [Set.mem_insert_iff, edge_eq, one'] at k ⊢
  · obtain ⟨t, h⟩ := h.step (e := edge i 0 3 (by decide))
      (by simp [Set.mem_insert_iff, edge_eq, fresh])
      (by simp [mem_add, none, c])
    refine won h (i := i) (z := 0) fun y k => ?_
    fin_cases y <;> simp [Set.mem_insert_iff, edge_eq, one] at k ⊢

/-- **Free edges can cost Breaker an edge.** On infinitely many disjoint copies of `K₄` Maker has, against
every strategy of Breaker, an infinite legal play after which Breaker has no edge at some vertex. In full
plays he can have an edge at every vertex, see `full_copies` in `FullPlay.lean`. -/
theorem free_edges (σ : List copies.edgeSet → Option copies.edgeSet) :
    ∃ a, (∀ n, MakerLegal σ a n) ∧
      ((∀ n, BreakerLegal σ a n) → ∃ v, deg {e | ∃ n, e ∈ breakerSet σ a n} v = 0) := by
  -- she opens every copy once
  let o : ℕ → copies.edgeSet := fun i => edge i 0 1 (by decide)
  have maker {n i x y k} (h : edge i x y k ∈ makerSet o n) : i < n ∧ edge i x y k = o i := by
    obtain ⟨j, hj, h⟩ := h
    obtain rfl := (edge_eq.mp h).1
    exact ⟨hj, h.symm⟩
  let Home (n : ℕ) : Prop := ∃ x y k, reply σ o n = some (edge n x y k)
  have breaker {n : ℕ} (home : ∀ j < n, Home j) {i x y k} (h : edge i x y k ∈ breakerSet σ o n) : i < n := by
    obtain ⟨j, hj, h⟩ := h
    obtain ⟨x', y', k', h'⟩ := home j hj
    obtain rfl := (edge_eq.mp (Option.some.inj (h.symm.trans h'))).1
    exact hj
  have legal {n : ℕ} (home : ∀ j < n, Home j) : MakerLegal σ o (n+1) := fun k hk =>
    ⟨fun h => absurd (maker h).1 (lt_irrefl k),
      fun h => absurd (breaker (fun j hj => home j (by omega)) h) (lt_irrefl k)⟩
  by_cases all : ∀ n, Home n
  · -- he always answers in the same copy, so copy 0 keeps two bare vertices
    refine ⟨o, fun n k hk => legal (fun j _ => all j) k (hk.trans n.lt_succ_self), fun _ => ?_⟩
    obtain ⟨x, y, k, h⟩ := all 0
    obtain ⟨z, hz⟩ := (by decide : ∀ x y : Fin 4, ∃ z, ¬ (z = x ∨ z = y)) x y
    refine ⟨(0,z), deg_zero ?_⟩
    rintro e ⟨n, j, _, r⟩ q
    obtain ⟨x', y', k', h'⟩ := all j
    obtain rfl := Option.some.inj (r.symm.trans h')
    obtain ⟨rfl, _⟩ := mem_edge.mp q
    rw [h] at h'
    obtain ⟨_, t⟩ := edge_eq.mp (Option.some.inj h')
    have := (mem_edge.mp q).2
    grind
  · -- the first time he does not, she wins in that copy
    push Not at all
    have ex : ∃ n, ¬ Home n := all
    let n := Nat.find ex
    have home : ∀ j < n, Home j := fun j hj => not_not.mp (Nat.find_min ex hj)
    refine double (i := n) ⟨o, legal home, rfl, rfl⟩ ⟨n, n.lt_succ_self, rfl⟩
      (fun x y k h => (maker h).2) fun x y k h => ?_
    rw [breakerSet_succ] at h
    rcases h with h | h
    · exact absurd (breaker home h) (lt_irrefl n)
    · exact Nat.find_spec ex ⟨x, y, k, h⟩

/-! ## One copy

The six labels are the edges `01 02 03 12 13 23` of `K₄`. -/

def k4 : Fin 6 → Finset (Fin 4) := ![{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]

/-- search through all plays of at most `n` rounds -/
def search : ℕ → Finset (Fin 6) → Finset (Fin 6) → Bool
  | 0, F, B => decide (F = ∅ ∧ ∀ v, 1 ≤ DegreeGame.degree k4 B v)
  | n+1, F, B => decide (F ≠ ∅) &&
      decide (∀ e ∈ F, ∃ f ∈ F.erase e, search n ((F.erase e) \ {f}) (B ∪ {f}) = true)

lemma search_sound (n : ℕ) : ∀ F M B, search n F B = true →
    DegreeGame.BreakerKeeps (fun free _ breaker => free = ∅ → ∀ v, 1 ≤ DegreeGame.degree k4 breaker v) F M B := by
  induction n with
  | zero =>
    intro F M B h
    obtain ⟨rfl, k⟩ := of_decide_eq_true h
    exact .intro (fun _ => k) (fun _ => ∅) (by simp) (by simp)
  | succ n ih =>
    intro F M B h
    simp only [search, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ne, h⟩ := h
    choose! f hf k using h
    exact .intro (fun z => absurd z ne) (fun e => {f e}) (fun e he => .inr ⟨f e, hf e he, rfl⟩)
      fun e he => ih _ _ _ (k e he)

/-- On one `K₄` Breaker, moving second, can finish with an edge at every vertex. -/
theorem one_copy : DegreeGame.BreakerKeeps
    (fun free _ breaker => free = ∅ → ∀ v, 1 ≤ DegreeGame.degree k4 breaker v) Finset.univ ∅ ∅ :=
  search_sound 3 _ _ _ (by decide +kernel)

end
end Infinite

#print axioms Infinite.one_copy
#print axioms Infinite.free_edges
#print axioms Infinite.copies_regular
