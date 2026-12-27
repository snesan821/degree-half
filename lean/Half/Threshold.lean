import Half.Difference

/-! Lemma 15 and Theorem 3 of the paper. -/

namespace Half.Root.Walk
open Real
noncomputable section

lemma polynomial {v n a c : ℝ} (mode : (a=1/2 ∧ c=11/20) ∨ (a=1 ∧ c=31/20))
    (h : 25/4*v ≤ n) (sizes : (v = 1 ∧ 7 ≤ n) ∨ 4 ≤ v) :
    16/25*v*(n+a+(v-1)/6)^2 < (n+c)*(n/4+v/2)^2 := by
  let t := n-25/4*v
  have tn : 0 ≤ t := sub_nonneg.mpr h
  have vp : 0 < v := by rcases sizes with s|s <;> linarith
  have core : 0 < 1/5*v^3 - 2/5*v^2 - 1/2*v + 2*t*v^2 := by
    rcases sizes with ⟨e,b⟩|l
    · unfold t
      rw [e]
      linarith
    linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg v),
      mul_le_mul_of_nonneg_right l vp.le,vp,mul_nonneg tn (sq_nonneg v)]
  have id : n = t+25/4*v := by unfold t; ring
  rw [id]
  rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    linarith only [core, pow_nonneg tn 3, sq_nonneg t, mul_nonneg (sq_nonneg t) vp.le,
      mul_nonneg tn (sq_nonneg v),mul_nonneg tn vp.le, pow_nonneg vp.le 3,sq_nonneg v,vp]

lemma enough {n b a c m : ℝ} (mode : (a=1/2 ∧ c=11/20) ∨ (a=1 ∧ c=31/20))
    (h : 25/4*b^2 ≤ n) (sizes : (b^2 = 1 ∧ 7 ≤ n) ∨ 4 ≤ b^2)
    (mass : (n+c)*m^2 ≤ 16/25) :
    b*((n+a)*m) + (b^3-b)/6*m < n/4+b^2/2 := by
  have k := polynomial mode h sizes
  have cp : 0 < c := by rcases mode with m|m <;> linarith
  have np : 0 < n := by rcases sizes with s|s <;> linarith
  by_contra! bad
  have sq := pow_le_pow_left₀ (by positivity) bad 2
  linarith only [k,mul_le_mul_of_nonneg_left sq (show 0 ≤ n+c by positivity),
    mul_le_mul_of_nonneg_right mass (show 0 ≤ b^2*(n+a+(b^2-1)/6)^2 by positivity)]

lemma excess {n b : ℕ} (hd : 0 < n) (small : (b:ℝ) ≤ 2/5*√n) :
    (n:ℝ) < 4*U n b := by
  by_cases z : b = 0
  · rw [z,Nat.cast_zero,center]
    linarith [show 0 < (n:ℝ) by exact_mod_cast hd]
  have h : 25/4*(b:ℝ)^2 ≤ n := by
    have p := pow_le_pow_left₀ (by positivity) small 2
    rw [mul_pow,sq_sqrt (by positivity)] at p
    linarith
  have sizes : ((b:ℝ)^2 = 1 ∧ 7 ≤ (n:ℝ)) ∨ 4 ≤ (b:ℝ)^2 := by
    by_cases e : b = 1
    · subst b
      norm_num at h ⊢
      have : 25 ≤ 4*n := by exact_mod_cast (show (25:ℝ) ≤ 4*n by linarith)
      exact_mod_cast (show 7 ≤ n by omega)
    right
    have : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
    nlinarith
  have four : 4 ≤ n := by
    exact_mod_cast (show (4:ℝ) ≤ n by rcases sizes with a|a <;> linarith)
  have k := lower n b
  rw [initial,peak] at k
  rcases alternate n with e|e
  · rw [e,mul_zero,zero_add,zero_add] at k
    have m := center_bound (n+1) (by omega)
    push_cast at m
    have r := enough (a:=1) (c:=31/20) (m:=p (n+1)) (.inr ⟨rfl,rfl⟩) h sizes
      (by linarith only [m])
    linarith only [k,r]
  rw [e,mul_zero,add_zero,add_zero] at k
  linarith only [k,enough (.inl ⟨rfl,rfl⟩) h sizes (center_bound n four)]

open Finset

theorem average_lower {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 0 < d)
    (avg : (Fintype.card V:ℝ)*d ≤ ∑ v, (G.degree v:ℝ)) :
    Forces (fun M B => ∃ v, (⌊2/5*√d⌋₊:ℝ)+1 ≤ taken ends M v - taken ends B v)
      G.edgeFinset ∅ ∅ := by
  let b := ⌊2/5*√d⌋₊
  apply criterion (b:=b) G (lt_of_lt_of_le (by positivity) avg) le_rfl
  have a := excess (b:=b) hd (Nat.floor_le (by positivity))
  obtain ⟨s,h⟩ := supporting b d
  have z := h 0
  simp [U] at z
  have sp : 0 < 4*s-1 := by
    apply pos_of_mul_pos_left _ (show 0 ≤ (d:ℝ) by positivity)
    linarith only [a,z]
  have sum := sum_le_sum (s:=(univ:Finset V)) fun i _ => h (G.degree i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at sum
  linarith only [sum,mul_le_mul_of_nonneg_left avg sp.le,
    mul_lt_mul_of_pos_left a (show 0 < (Fintype.card V:ℝ) by positivity)]

end
end Half.Root.Walk
