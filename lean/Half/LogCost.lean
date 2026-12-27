import Half.Simplex

/-! The logarithmic charge `L`. Lemma 5 of the paper. -/

namespace Half
open Finset Real
noncomputable section
variable {V : Type} {p q x z : V → ℝ} {A B C : Finset V}

lemma Pos.total (hp : Pos p) (ne : C.Nonempty) : 0 < ∑ i ∈ C, p i :=
  sum_pos (fun i _ => hp i) ne

lemma Pos.sum_mono (hp : Pos p) (s : A ⊆ B) : ∑ i ∈ A, p i ≤ ∑ i ∈ B, p i :=
  sum_le_sum_of_subset_of_nonneg s fun i _ _ => (hp i).le

lemma Pos.le_total (hp : Pos p) {i : V} (hi : i ∈ C) : p i ≤ ∑ j ∈ C, p j :=
  single_le_sum (fun j _ => (hp j).le) hi

namespace Root

def cost (C : Finset V) (p z : V → ℝ) := ∑ i ∈ C, p i * -log (z i)

lemma cost_plus (C : Finset V) (p q z : V → ℝ) :
    cost C (p+q) z = cost C p z + cost C q z := by
  simp only [cost,Pi.add_apply,add_mul,sum_add_distrib]

lemma cost_scale (C : Finset V) (c : ℝ) (p z : V → ℝ) :
    cost C (c • p) z = c * cost C p z := by
  simp [cost,mul_assoc,mul_sum]

namespace Dep
variable [DecidableEq V] (D : Dep V)

def MinAt (C : Finset V) (p z : V → ℝ) :=
  Pos z ∧ D.Good C z ∧ ∀ w, Pos w → D.Good C w → cost C p z ≤ cost C p w

lemma term_nn (hp : Pos p) (hz : Pos z) (g : D.Good C z) (i : V) (hi : i ∈ C) :
    0 ≤ p i * -log (z i) :=
  mul_nonneg (hp i).le (neg_nonneg.mpr (log_nonpos (hz i).le (D.coord g hi)))

lemma cost_nn (hp : Pos p) (hz : Pos z) (g : D.Good C z) : 0 ≤ cost C p z :=
  sum_nonneg (D.term_nn hp hz g)

variable [Fintype V]

lemma exists_min (hp : Pos p) (C : Finset V) : ∃ z, D.MinAt C p z := by
  let N := Fintype.card V + 1
  have hn : 1 ≤ N := Nat.succ_pos _
  let b : V → ℝ := fun _ => 1 / (4*N)
  have hb : Pos b := by intro i; have h : 0 < N := hn; unfold b; positivity
  have gb : D.Good C b := D.uniform hn (fun _ => (card_le_univ _).trans (Nat.le_succ _)) C
  let M := cost C p b
  let l := fun i => exp (-M / p i)
  let K := Set.Icc l (fun _ : V => (1 : ℝ)) ∩ {z | D.Good C z}
  have bound (w : V → ℝ) (hw : Pos w) (gw : D.Good C w) (low : cost C p w ≤ M) :
      ∃ u ∈ K, cost C p u = cost C p w := by
    let u := fun i => if i ∈ C then w i else 1
    have eq : ∀ i ∈ C, u i = w i := fun i hi => ite_eq_left hi
    refine ⟨u,⟨⟨?_,?_⟩,?_⟩,sum_congr rfl (fun i hi => by rw [eq i hi])⟩
    · intro i
      by_cases hi : i ∈ C
      · rw [eq i hi]
        apply (le_log_iff_exp_le (hw i)).mp
        apply (div_le_iff₀ (hp i)).mpr
        have a : p i * -log (w i) ≤ cost C p w :=
          single_le_sum (f:=fun i => p i * -log (w i)) (D.term_nn hp hw gw) hi
        linarith
      · change exp _ ≤ ite _ _ _
        rw [ite_eq_right hi,exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (D.cost_nn hp hb gb)) (hp i).le
    · intro i
      simp only [u]
      split
      · exact D.coord gw ‹_›
      exact le_rfl
    · intro S s
      rw [D.Q_congr (z:=u) (w:=w) (fun i hi => eq i (s hi))]
      exact gw S s
  have compact : IsCompact K := by
    apply isCompact_Icc.inter_right
    simp only [Good,Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_le continuous_const (D.Q_cont S)
  have pos : ∀ w ∈ K, Pos w := fun _ h i => (exp_pos _).trans_le (h.1.1 i)
  have cont : ContinuousOn (fun w => cost C p w) K := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul (((continuous_apply i).continuousOn.log
      fun w hw => (pos w hw i).ne').neg)
  obtain ⟨b',hb',e⟩ := bound b hb gb le_rfl
  obtain ⟨w,hw,h⟩ := compact.exists_isMinOn ⟨_,hb'⟩ cont
  refine ⟨w,pos w hw,hw.2,fun v hv gv => ?_⟩
  rcases le_total (cost C p v) M with low|high
  · obtain ⟨u,hu,eq⟩ := bound v hv gv low
    exact (h hu).trans_eq eq
  exact (h hb').trans (e.le.trans high)

def L (C : Finset V) (p : V → ℝ) := sInf {a | ∃ z, Pos z ∧ D.Good C z ∧ a = cost C p z}

omit [Fintype V] in
lemma L_le (hp : Pos p) (hz : Pos z) (g : D.Good C z) : D.L C p ≤ cost C p z := by
  unfold L
  refine csInf_le ?_ ⟨z,hz,g,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨w,hw,gw,rfl⟩
  exact D.cost_nn hp hw gw

omit [Fintype V] in
lemma L_eq (hp : Pos p) (h : D.MinAt C p z) : D.L C p = cost C p z := by
  refine le_antisymm (D.L_le hp h.1 h.2.1) (le_csInf ⟨_,z,h.1,h.2.1,rfl⟩ ?_)
  rintro _ ⟨w,hw,gw,rfl⟩
  exact h.2.2 w hw gw

lemma L_nn (C : Finset V) (hp : Pos p) : 0 ≤ D.L C p := by
  obtain ⟨z,hz⟩ := D.exists_min hp C
  rw [D.L_eq hp hz]
  exact D.cost_nn hp hz.1 hz.2.1

omit [Fintype V] in
lemma L_upper {N : ℕ} (hn : 1 ≤ N) (bd : ∀ i, (D.N i).card ≤ N) (C : Finset V)
    (hp : Pos p) : D.L C p ≤ log (4*N) * ∑ j ∈ C, p j := by
  have hn' : 0 < N := hn
  refine (D.L_le hp (by intro; dsimp; positivity) (D.uniform hn bd C)).trans_eq ?_
  simp only [cost,one_div,log_inv,neg_neg,← sum_mul,mul_comm]

lemma L_plus (C : Finset V) (hp : Pos p) (hq : Pos q) :
    D.L C p + D.L C q ≤ D.L C (p+q) := by
  obtain ⟨z,hz⟩ := D.exists_min (hp.plus hq) C
  rw [D.L_eq (hp.plus hq) hz,cost_plus]
  exact add_le_add (D.L_le hp hz.1 hz.2.1) (D.L_le hq hz.1 hz.2.1)

lemma L_scale (C : Finset V) (hp : Pos p) {c : ℝ} (hc : 0 < c) :
    D.L C (c • p) = c * D.L C p := by
  obtain ⟨z,hz⟩ := D.exists_min hp C
  rw [D.L_eq hp hz,← cost_scale]
  apply D.L_eq (hp.scale hc)
  refine ⟨hz.1,hz.2.1,fun w hw gw => ?_⟩
  rw [cost_scale,cost_scale]
  exact mul_le_mul_of_nonneg_left (hz.2.2 w hw gw) hc.le

end Dep
end Root
end
end Half
