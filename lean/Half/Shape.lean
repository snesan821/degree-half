import Half.Part
namespace Half
open Finset Par
noncomputable section
variable {V : Type} {d m : ℕ} {F : Finset (Sym2 V)} {C : Finset V}
  {p q x : V → ℝ} {s : Ratios V} {c : ℝ}

lemma peak_scale (hc : 0 < c) (F : Finset (Sym2 V)) (x : V → ℝ) :
    peak F (c • x) = c * peak F x := by
  apply le_antisymm
  · apply peak_le (mul_nonneg hc.le (peak_spec _ _).1)
    intro e he
    rw [pe_scale]
    exact mul_le_mul_of_nonneg_left ((peak_spec _ _).2 e he) hc.le
  rw [mul_comm,← le_div_iff₀ hc]
  apply peak_le (div_nonneg (peak_spec _ _).1 hc.le)
  intro e he
  rw [le_div_iff₀ hc,mul_comm,← pe_scale]
  exact (peak_spec _ _).2 e he

namespace Rows
variable [DecidableEq V] (U : Rows V d)

lemma forecast_scale (m : ℕ) (x : V → ℝ) (c : ℝ) :
    U.forecast C s m (c • x) = c • U.forecast C s m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have eq : U.step C s (m+1) (c • x) = c • U.step C s (m+1) x := by
      funext j
      simp only [step,mass,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc]
    rw [forecast,eq,ih,forecast]

/-- Fix terminal fractions, so the maximum is paid linearly in the part mass. -/
def fixed (F : Finset (Sym2 V)) (C : Finset V) (m : ℕ) (s : Ratios V) (x p : V → ℝ) :=
  fee d m C.card * (∑ i ∈ C, p i) + (U.rates C p s m +
    (∑ j ∈ C, a d (m+1) * ((∑ i ∈ C, p i)*x j - p j * Real.log (x j))) +
    (∑ i ∈ C, p i) * U.top F C s m x)

lemma fixed_eq (hp : Pos p) (ne : C.Nonempty) :
    U.fixed F C m s x p = U.block F C p m s ((∑ i ∈ C, p i) • x) := by
  have h := hp.total ne
  unfold fixed block charge terms terminal top
  rw [U.forecast_scale,peak_scale h]
  simp only [Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ h.ne']

lemma fixed_plus (p q : V → ℝ) :
    U.fixed F C m s x (p+q) = U.fixed F C m s x p + U.fixed F C m s x q := by
  simp only [fixed,rates,ratio,mass,Pi.add_apply,sum_add_distrib,add_mul,mul_add,add_div,
    sub_eq_add_neg,neg_add]
  ring

lemma fixed_scale (p : V → ℝ) (c : ℝ) :
    U.fixed F C m s x (c • p) = c * U.fixed F C m s x p := by
  have r : U.rates C (c • p) s m = c * U.rates C p s m := by
    unfold rates
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [ratio,mass,Pi.smul_apply,smul_eq_mul,← mul_sum]
    ring
  unfold fixed
  rw [r]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
  have eq : (∑ j ∈ C, (c * (∑ i ∈ C, p i) * x j - c * p j * Real.log (x j))) =
      c * ∑ j ∈ C, ((∑ i ∈ C, p i) * x j - p j * Real.log (x j)) := by
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [eq]
  ring

variable [Fintype V]
lemma supporting (hd : 47 ≤ Real.log d) (hp : Pos p) (ne : C.Nonempty) (F : Finset (Sym2 V)) :
    ∃ m s x, U.part F p C = U.fixed F C m s x p ∧
      ∀ q, Pos q → U.part F q C ≤ U.fixed F C m s x q := by
  obtain ⟨m,s,y,al,h,eq⟩ := U.part_min hd hp F C
  have ok := U.feasible hp h
  let P := ∑ j ∈ C, p j
  have hP := hp.total ne
  let x := P⁻¹ • y
  refine ⟨m,s,x,?_,fun q hq => ?_⟩
  · rw [U.fixed_eq hp ne,smul_inv_smul₀ hP.ne']
    exact eq
  rw [U.fixed_eq hq ne]
  apply U.part_le hd hq al
  refine ⟨ok.1,fun j hj => ?_⟩
  have u := ok.2 j hj
  have hQ := hq.total ne
  change 0 < _ * (P⁻¹*y j) ∧ _ * (P⁻¹*y j) ≤ _
  exact ⟨mul_pos hQ (mul_pos (inv_pos.mpr hP) u.1),mul_le_of_le_one_right hQ.le
    ((inv_mul_le_iff₀ hP).mpr (by simpa using u.2))⟩

lemma part_plus (hd : 47 ≤ Real.log d) (hp : Pos p) (hq : Pos q) (F : Finset (Sym2 V))
    (C : Finset V) : U.part F p C + U.part F q C ≤ U.part F (p+q) C := by
  rcases C.eq_empty_or_nonempty with rfl|ne
  · rw [U.part_empty hd hp,U.part_empty hd hq,U.part_empty hd (hp.plus hq),add_zero]
  obtain ⟨_,_,_,eq,h⟩ := U.supporting hd (hp.plus hq) ne F
  rw [eq,fixed_plus]
  exact add_le_add (h _ hp) (h _ hq)

lemma part_scale (hd : 47 ≤ Real.log d) (hp : Pos p) (hc : 0 < c) (F : Finset (Sym2 V))
    (C : Finset V) : U.part F (c • p) C = c * U.part F p C := by
  rcases C.eq_empty_or_nonempty with rfl|ne
  · rw [U.part_empty hd hp,U.part_empty hd (hp.scale hc),mul_zero]
  obtain ⟨_,_,_,eq,h⟩ := U.supporting hd hp ne F
  obtain ⟨_,_,_,eq',h'⟩ := U.supporting hd (hp.scale hc) ne F
  apply le_antisymm
  · rw [eq,← fixed_scale]; exact h _ (hp.scale hc)
  rw [eq',fixed_scale]
  exact mul_le_mul_of_nonneg_left (h' _ hp) hc.le

end Rows
end
end Half
