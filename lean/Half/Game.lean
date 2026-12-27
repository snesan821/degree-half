import Half.Target

namespace Half
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] {F M B X : Finset (Sym2 V)} {d : ℕ}

lemma Board.sub (h : Board d X) (s : F ⊆ X) : Board d F :=
  ⟨fun e he => h.1 e (s he), fun v =>
    (card_le_card (filter_subset_filter _ s)).trans (h.2 v)⟩

omit [DecidableEq V] in
section
def Pos (p : V → ℝ) := ∀ i, 0 < p i

@[simp] lemma pe_mk (p : V → ℝ) (u v : V) : pe p s(u,v) = p u + p v := rfl
@[simp] lemma ce_mk (p : V → ℝ) (u v : V) : ce p s(u,v) = min (p u) (p v) := rfl
@[simp] lemma sq_mk (p : V → ℝ) (u v : V) : sq p s(u,v) = (p u - p v)^2 := rfl

lemma Pos.edge {p : V → ℝ} (h : Pos p) (e : Sym2 V) : 0 < pe p e :=
  e.inductionOn fun i j => add_pos (h i) (h j)

lemma Pos.inc {p : V → ℝ} (h : Pos p) {i : V} {e : Sym2 V} (hi : i ∈ e) :
    p i ≤ pe p e := by
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  exact le_add_of_nonneg_right (h j).le

end

/-- Build a strategy from a one-round invariant. Only replies to legal attacks matter. -/
theorem tree {w : ℝ} (I : Finset (Sym2 V) → Finset (Sym2 V) → Finset (Sym2 V) → Prop)
    (initial : I X ∅ ∅)
    (safe : ∀ {F M B}, I F M B → Safe w M B)
    (step : ∀ {F M B}, F ⊆ X → Disjoint F M → Disjoint F B → I F M B →
      ∀ e ∈ F, ∃ R, Reply (F.erase e) R ∧ I ((F.erase e) \ R) (insert e M) (B ∪ R)) :
    Holds w X ∅ ∅ := by
  suffices ∀ F M B, F ⊆ X → Disjoint F M → Disjoint F B → I F M B → Holds w F M B from
    this X ∅ ∅ Subset.rfl (disjoint_empty_right _) (disjoint_empty_right _) initial
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro M B sub fm fb inv
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact .done (safe inv)
    have go := step sub fm fb inv
    let R := fun e => if h : e ∈ F then (go e h).choose else ∅
    have spec : ∀ e ∈ F, Reply (F.erase e) (R e) ∧
        I ((F.erase e) \ R e) (insert e M) (B ∪ R e) := by
      intro e he
      simpa [R, he] using (go e he).choose_spec
    refine .play ne (safe inv) R (fun e he => (spec e he).1) ?_
    intro e he
    have s : (F.erase e) \ R e ⊆ F := (sdiff_subset.trans (erase_subset _ _))
    refine ih _ ⟨s, fun h => (notMem_erase e F) (mem_sdiff.mp (h he)).1⟩ _ _
      (s.trans sub) (disjoint_left.mpr ?_) (disjoint_left.mpr ?_) (spec e he).2
    · intro f hf k
      exact (mem_insert.mp k).elim (mem_erase.mp (mem_sdiff.mp hf).1).1
        (disjoint_left.mp fm (s hf))
    · intro f hf k
      exact (mem_union.mp k).elim (disjoint_left.mp fb (s hf)) (mem_sdiff.mp hf).2

omit [DecidableEq V] in
lemma someReply (F : Finset (Sym2 V)) : ∃ R, Reply F R := by
  rcases F.eq_empty_or_nonempty with h|⟨f,hf⟩
  · exact ⟨∅, .inl ⟨h,rfl⟩⟩
  · exact ⟨{f}, .inr ⟨f,hf,rfl⟩⟩

theorem easy {w : ℝ} (h : Board d X) (hw : d ≤ w) : Holds w X ∅ ∅ := by
  apply tree (fun _ M _ => M ⊆ X) (empty_subset _)
  · intro F M B s v
    have le : taken M v ≤ d := by unfold taken; exact_mod_cast (h.sub s).2 v
    exact (sub_le_self _ (by unfold taken; positivity)).trans (le.trans hw)
  intro F M B sub _ _ s e he
  obtain ⟨R,hr⟩ := someReply (F.erase e)
  exact ⟨R,hr,insert_subset (sub he) s⟩

variable [Fintype V]

lemma graph_board (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ v, G.degree v ≤ d) :
    Board d G.edgeFinset := by
  refine ⟨fun _ he => G.not_isDiag_of_mem_edgeFinset he, fun v => ?_⟩
  rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
  exact h v

lemma incidence_sum (h : Board d F) (p : V → ℝ) :
    ∑ e ∈ F, pe p e = ∑ i, p i * taken F i := by
  calc
    _ = ∑ e ∈ F, ∑ i : V, if i ∈ e then p i else 0 := by
      refine sum_congr rfl fun e => ?_
      induction e using Sym2.inductionOn with
      | _ i j =>
        intro he
        have ne := mt Sym2.mk_isDiag_iff.mpr (h.1 _ he)
        rw [← sum_filter, show (univ.filter fun a => a ∈ s(i,j)) = {i,j} by
          ext; simp [Sym2.mem_iff]]
        simp [ne]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      rfl

lemma degree_cost (h : Board d F) {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ e ∈ F, pe p e ≤ d * ∑ i, p i := by
  rw [incidence_sum h, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by unfold taken; exact_mod_cast h.2 i) (hp i)

/-- A single extra weight t at i suffices to separate any violating vertex. -/
lemma separate {x : V → ℝ} (h : ∀ p, Pos p → ∑ i, p i * x i ≤ 0) (i : V) : x i ≤ 0 := by
  by_contra! hi
  let t := (1 + |∑ j, x j|) / x i
  have ht : 0 < t := by unfold t; positivity
  have k := h (fun j => 1 + if j = i then t else 0) (by
    intro j; dsimp only; split <;> positivity)
  simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true, t, div_mul_cancel₀ _ hi.ne'] at k
  linarith [neg_le_abs (∑ j, x j)]

end
end Half
