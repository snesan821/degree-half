import Half.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Half
open Real
noncomputable section

def terminal (a p P x : ℝ) := a * (x - p * log (x / P))
def ratio (b p S G s : ℝ) := b * (p * log (s/G) + S/s)
def clampTo (l r x : ℝ) := max l (min r x)

lemma clamp_mem {l r : ℝ} (h : l ≤ r) (x : ℝ) :
    clampTo l r x ∈ Set.Icc l r :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- A bound with a necessary condition for equality. -/
structure Sharp (x y : ℝ) (P : Prop) : Prop where
  le : x ≤ y
  rigid : y ≤ x → P

lemma Sharp.sum {ι : Type} {f g : ι → ℝ} {P : ι → Prop} {C : Finset ι}
    (h : ∀ j ∈ C, Sharp (f j) (g j) (P j)) :
    Sharp (∑ j ∈ C, f j) (∑ j ∈ C, g j) (∀ j ∈ C, P j) := by
  have le := fun j hj => (h j hj).le
  refine ⟨Finset.sum_le_sum le,fun eq j hj => (h j hj).rigid ?_⟩
  exact le_of_not_gt fun gt => (Finset.sum_lt_sum le ⟨j,hj,gt⟩).not_ge eq

/-- Project the terminal coordinate. Its saving pays for the worst possible
    increase of a maximum, with no choice of active edge. -/
lemma terminal_project {p P x ε L a : ℝ} (hp : 0 < p) (hP : 0 < P)
    (hx : 0 < x) (he : 0 < ε) (hL : 0 < L) (ha : a = 4*L/ε) :
    let y := clampTo (p/(1+ε)) p x
    Sharp (terminal a p P y + 2*L*max 0 (y-x)) (terminal a p P x) (y = x) := by
  subst a
  let l := p/(1+ε)
  have hl : 0 < l := by unfold l; positivity
  have lp : l ≤ p := div_le_self hp.le (by linarith)
  change Sharp (terminal _ _ _ (clampTo l p x) + _) _ _
  unfold terminal clampTo
  rcases le_total x l with h|h
  · rw [min_eq_right (h.trans lp),max_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    have g := terminal_gain hp hP hx hl
    rw [show p/l = 1+ε by unfold l; field_simp,add_sub_cancel_left] at g
    have k := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4*L/ε)
    rw [← mul_assoc,div_mul_cancel₀ _ he.ne'] at k
    refine ⟨by linarith [mul_nonneg hL.le (sub_nonneg.mpr h)],fun r => ?_⟩
    exact le_antisymm (le_of_not_gt fun lt => by linarith [mul_pos hL (sub_pos.mpr lt)]) h
  rw [max_eq_right (le_min lp h),max_eq_left (sub_nonpos.mpr (min_le_right _ _)),mul_zero,add_zero]
  rcases le_or_gt x p with b|b
  · rw [min_eq_right b]
    exact ⟨le_rfl,fun _ => rfl⟩
  rw [min_eq_left b.le]
  have h := log_lt_sub_one_of_pos (div_pos hx hp) ((one_lt_div hp).mpr b).ne'
  rw [log_div hx.ne' hp.ne'] at h
  have g := mul_lt_mul_of_pos_right h hp
  rw [sub_mul _ 1, div_mul_cancel₀ _ hp.ne'] at g
  have strict : p - p * log (p/P) < x - p * log (x/P) := by
    rw [log_div hp.ne' hP.ne',log_div hx.ne' hP.ne']
    linarith
  have lt := mul_lt_mul_of_pos_left strict (by positivity : 0 < 4*L/ε)
  exact ⟨lt.le,fun r => (lt.not_ge r).elim⟩

/-- Project a ratio with the downstream forecast numerator Z already at most S.
    This is a finite secant inequality at the far endpoint of the move. -/
lemma ratio_project {p S G s η L b Z : ℝ} (hp : 0 < p) (hZ : 0 ≤ Z) (hS : Z ≤ S)
    (hG : 0 < G) (hs : G ≤ s) (he : 0 < η) (he1 : η ≤ 1)
    (hL : 0 < L) (hb : b = 8*L/η) :
    let m := max G (S / p)
    let y := clampTo m ((1+η)*m) s
    Sharp (ratio b p S G y + 2*L*max 0 (Z/y - Z/s)) (ratio b p S G s) (y = s) := by
  subst b
  let m := max G (S / p)
  let t := (1+η)*m
  have hm : 0 < m := lt_max_of_lt_left hG
  have ht : 0 < t := mul_pos (by positivity) hm
  have mt : m ≤ t := le_mul_of_one_le_left hm.le (by linarith)
  have hsp := hG.trans_le hs
  have nn := hZ.trans hS
  change Sharp (ratio _ _ _ _ (clampTo m t s) + _) _ _
  unfold clampTo ratio
  rcases le_total s m with h|h
  · rw [min_eq_right (h.trans mt),max_eq_left h,
        max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_left hZ hsp h)),mul_zero,add_zero]
    refine ⟨mul_le_mul_of_nonneg_left (ratio_opt hp nn hG hs) (by positivity),fun rev => ?_⟩
    rcases h.eq_or_lt with e|lt
    · exact e.symm
    have sm : s < S/p := (lt_max_iff.mp lt).resolve_left hs.not_gt
    have id : S = m*p := by rw [show m = S/p from max_eq_right (hs.trans sm.le),div_mul_cancel₀ _ hp.ne']
    have hlog := log_lt_sub_one_of_pos (div_pos hm hsp) ((one_lt_div hsp).mpr lt).ne'
    rw [log_div hm.ne' hsp.ne'] at hlog
    have g := mul_lt_mul_of_pos_right hlog hp
    rw [sub_mul _ 1,div_mul_eq_mul_div,id.symm] at g
    have strict : p*log (m/G) + S/m < p*log (s/G) + S/s := by
      rw [log_div hm.ne' hG.ne',log_div hsp.ne' hG.ne',
        show S/m = p by rw [id]; field_simp]
      linarith
    exact ((mul_lt_mul_of_pos_left strict (by positivity : 0 < 8*L/η)).not_ge rev).elim
  rw [max_eq_right (le_min mt h)]
  rcases le_or_gt s t with k|kt
  · rw [min_eq_right k,sub_self,max_self,mul_zero,add_zero]
    exact ⟨le_rfl,fun _ => rfl⟩
  have k := kt.le
  rw [min_eq_left k,max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_left hZ ht k))]
  have Sm : S ≤ p*m := by
    rw [mul_comm]; exact (div_le_iff₀ hp).mp (le_max_right _ _)
  have St : (1+η) * (S/t) ≤ p := by
    rw [← mul_div_assoc,div_le_iff₀ ht,show p*t = (1+η)*(p*m) by unfold t; ring]
    exact mul_le_mul_of_nonneg_left Sm (by positivity)
  have small : η*p ≤ 2 * (p - S/t) := by
    nlinarith [mul_le_mul_of_nonneg_right he1 (by nlinarith [div_nonneg nn ht.le] : 0 ≤ p-S/t)]
  have zt : Z/t ≤ p := (div_le_div_of_nonneg_right hS ht.le).trans
    (by nlinarith [div_nonneg nn ht.le])
  have lg := log_nonneg ((one_le_div ht).mpr k)
  have diff : Z/t - Z/s ≤ p*log (s/t) := by
    have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hsp ht))
      (div_nonneg hZ ht.le)
    rw [show Z/t * (1 - (s/t)⁻¹) = Z/t - Z/s by field_simp] at a
    exact a.trans (mul_le_mul_of_nonneg_right zt lg)
  have gain := ratio_gain (p:=p) nn hG hsp ht
  have g : η*(Z/t - Z/s) ≤ 2*((p*log (s/G) + S/s) - (p*log (t/G) + S/t)) := by
    linarith [mul_le_mul_of_nonneg_right small lg,mul_le_mul_of_nonneg_left diff he.le]
  have c := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 4*L/η)
  rw [← mul_assoc,div_mul_cancel₀ _ he.ne'] at c
  have u := mul_nonneg hL.le (sub_nonneg.mpr (div_le_div_of_nonneg_left hZ ht k))
  rw [show 8*L/η = 2*(4*L/η) by ring]
  have pos : 0 < p - S/t := by linarith [mul_pos he hp]
  have strict := (mul_pos pos (log_pos ((one_lt_div ht).mpr kt))).trans_le gain
  have z := mul_pos (by positivity : 0 < 4*L/η) strict
  constructor
  · linarith
  intro rev
  exfalso
  linarith

end
end Half
