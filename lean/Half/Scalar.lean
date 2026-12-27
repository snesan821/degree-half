import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! Scalar inequalities for the one-half theorem: the entropy term `H` and
the one-variable optima behind (17). -/

namespace Half
open Real Set
noncomputable section

/-- `H(a,b)`, the entropy term of the budget (7) -/
def H (a b : ℝ) : ℝ := (a + b) * log (a + b) - a * log a - b * log b

theorem H_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ H a b := by
  have h1 : log a ≤ log (a + b) := log_le_log ha (by linarith)
  have h2 : log b ≤ log (a + b) := log_le_log hb (by linarith)
  unfold H
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le]

/-- the tangent bound at the midpoint, one summand -/
lemma half_term {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    a * log s - a * log a - a * log 2 ≤ s / 2 - a := by
  have h := log_le_sub_one_of_pos (show 0 < s / (2 * a) by positivity)
  rw [log_div hs.ne' (by positivity), log_mul (by norm_num) ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (s / (2 * a) - 1) = s / 2 - a := by field_simp
  rw [e] at h'
  linarith

theorem H_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : H a b ≤ (a + b) * log 2 := by
  have h1 := half_term ha (add_pos ha hb)
  have h2 := half_term hb (add_pos ha hb)
  unfold H
  linarith

theorem H_smul {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    H (c * a) (c * b) = c * H a b := by
  unfold H
  rw [← mul_add, log_mul hc.ne' (add_pos ha hb).ne', log_mul hc.ne' ha.ne',
    log_mul hc.ne' hb.ne']
  ring

/-- binary entropy plus twice the square -/
def ent2 (x : ℝ) : ℝ := -(x * log x) - (1 - x) * log (1 - x) + 2 * x ^ 2

lemma ent2_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt ent2 (-log x + log (1 - x) + 4 * x) x := by
  have h1 : x ≠ 0 := hx.1.ne'
  have h2 : 1 - x ≠ 0 := by linarith [hx.2]
  have a1 := (hasDerivAt_id x).mul (hasDerivAt_log h1)
  have s : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have a2 := s.mul (s.log h2)
  have a3 := ((hasDerivAt_id x).pow 2).const_mul 2
  refine ((a1.neg.sub a2).add a3).congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma ent2_deriv2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => -log x + log (1 - x) + 4 * x) (-(1 / x) - 1 / (1 - x) + 4) x := by
  have h1 : x ≠ 0 := hx.1.ne'
  have h2 : 1 - x ≠ 0 := by linarith [hx.2]
  have s : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have a3 := (hasDerivAt_id x).const_mul 4
  refine (((hasDerivAt_log h1).neg.add (s.log h2)).add a3).congr_deriv ?_
  simp only [one_div, mul_one]
  ring

lemma ent2_concave : ConcaveOn ℝ (Ioo (0 : ℝ) 1) ent2 := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => -log x + log (1 - x) + 4 * x)
    (f'' := fun x => -(1 / x) - 1 / (1 - x) + 4) (convex_Ioo 0 1)
    (fun x hx => (ent2_deriv hx).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · intro x hx
    rw [interior_Ioo] at hx
    exact (ent2_deriv hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact (ent2_deriv2 hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    have h1 : 0 < x := hx.1
    have h2 : 0 < 1 - x := by linarith [hx.2]
    have e : -(1 / x) - 1 / (1 - x) + 4 = -((1 - 2 * x) ^ 2 / (x * (1 - x))) := by
      field_simp
      ring
    show -(1 / x) - 1 / (1 - x) + 4 ≤ 0
    rw [e]
    have : 0 ≤ (1 - 2 * x) ^ 2 / (x * (1 - x)) := by positivity
    linarith

/-- `w` times `ent2` at a fraction, written with the two amounts -/
lemma ent2_amount {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (p + q) * ent2 (p / (p + q)) =
      (p + q) * log (p + q) - p * log p - q * log q + 2 * (p + q) * (p / (p + q)) ^ 2 := by
  have hw : 0 < p + q := add_pos hp hq
  have e : 1 - p / (p + q) = q / (p + q) := by field_simp; ring
  unfold ent2
  rw [e, log_div hp.ne' hw.ne', log_div hq.ne' hw.ne']
  field_simp
  ring

/-- the exact strong-concavity gap -/
theorem H_gap_strong {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    2 * ((p + q) * (p' + q') / (p + q + (p' + q'))) * (p / (p + q) - p' / (p' + q')) ^ 2
      ≤ H (p + q) (p' + q') - H p p' - H q q' := by
  have hw : 0 < p + q := add_pos hp hq
  have hw' : 0 < p' + q' := add_pos hp' hq'
  have hs : 0 < (p + q) + (p' + q') := add_pos hw hw'
  have m1 : p / (p + q) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hw).2 (by linarith)⟩
  have m2 : p' / (p' + q') ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hw').2 (by linarith)⟩
  have c := ent2_concave.2 m1 m2
    (show 0 ≤ (p + q) / ((p + q) + (p' + q')) by positivity)
    (show 0 ≤ (p' + q') / ((p + q) + (p' + q')) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at c
  have e : (p + q) / ((p + q) + (p' + q')) * (p / (p + q))
      + (p' + q') / ((p + q) + (p' + q')) * (p' / (p' + q')) = (p + p') / ((p + p') + (q + q')) := by
    have e1 : (p + p') + (q + q') = (p + q) + (p' + q') := by ring
    rw [e1]
    field_simp
  rw [e] at c
  have c' := mul_le_mul_of_nonneg_left c hs.le
  have z : (p + q + (p' + q')) * ((p + q) / ((p + q) + (p' + q')) * ent2 (p / (p + q))
      + (p' + q') / ((p + q) + (p' + q')) * ent2 (p' / (p' + q')))
      = (p + q) * ent2 (p / (p + q)) + (p' + q') * ent2 (p' / (p' + q')) := by
    field_simp
  have e2 : (p + q) + (p' + q') = (p + p') + (q + q') := by ring
  rw [z, ent2_amount hp hq, ent2_amount hp' hq', e2,
    ent2_amount (add_pos hp hp') (add_pos hq hq')] at c'
  have sqs : 2 * ((p + q) * (p' + q') / (p + q + (p' + q'))) * (p / (p + q) - p' / (p' + q')) ^ 2
      = 2 * (p + q) * (p / (p + q)) ^ 2 + 2 * (p' + q') * (p' / (p' + q')) ^ 2
        - 2 * (p + p' + (q + q')) * ((p + p') / (p + p' + (q + q'))) ^ 2 := by
    rw [← e2]
    field_simp
    ring
  rw [sqs]
  unfold H
  rw [e2]
  linarith

/-- (25): prices `p, q` at one end and `p', q'` at the other end of an edge, `w = p + q` -/
theorem H_gap {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    min (p + q) (p' + q') * (p / (p + q) - p' / (p' + q')) ^ 2
      ≤ H (p + q) (p' + q') - H p p' - H q q' := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (H_gap_strong hp hq hp' hq')
  have hw : 0 < p + q := add_pos hp hq
  have hw' : 0 < p' + q' := add_pos hp' hq'
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total (p + q) (p' + q') with l | l
  · rw [min_eq_left l]; nlinarith
  · rw [min_eq_right l]; nlinarith

theorem H_superadd {p q p' q' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q') :
    H p p' + H q q' ≤ H (p + q) (p' + q') := by
  have h := H_gap hp hq hp' hq'
  have : 0 ≤ min (p + q) (p' + q') * (p / (p + q) - p' / (p' + q')) ^ 2 :=
    mul_nonneg (le_min (add_pos hp hq).le (add_pos hp' hq').le) (sq_nonneg _)
  linarith

/-- terminal charge of (9): the finite gain when `x` moves to `y`, in either direction -/
theorem terminal_gain {p P x y : ℝ} (hp : 0 < p) (hP : 0 < P) (hx : 0 < x) (hy : 0 < y) :
    (p / y - 1) * (y - x) ≤ (x - p * log (x / P)) - (y - p * log (y / P)) := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  rw [log_div hx.ne' hP.ne', log_div hy.ne' hP.ne']
  have h' := mul_le_mul_of_nonneg_left h hp.le
  have e : (p / y - 1) * (y - x) = x - y - p * (x / y - 1) := by field_simp; ring
  rw [e]
  linarith

theorem terminal_opt {p P x : ℝ} (hp : 0 < p) (hP : 0 < P) (hx : 0 < x) :
    p - p * log (p / P) ≤ x - p * log (x / P) := by
  have h := terminal_gain hp hP hx hp
  rw [div_self hp.ne', sub_self, zero_mul] at h
  linarith

/-- ratio charge of (9): the finite gain when the ratio `s` moves to `s'`, in either direction -/
theorem ratio_gain {p S G s s' : ℝ} (hS : 0 ≤ S) (hG : 0 < G) (hs : 0 < s) (hs' : 0 < s') :
    (p - S / s') * log (s / s') ≤ (p * log (s / G) + S / s) - (p * log (s' / G) + S / s') := by
  have h := log_le_sub_one_of_pos (div_pos hs' hs)
  rw [log_div hs'.ne' hs.ne'] at h
  rw [log_div hs.ne' hG.ne', log_div hs'.ne' hG.ne', log_div hs.ne' hs'.ne']
  have h' := mul_le_mul_of_nonneg_left h (div_nonneg hS hs'.le)
  have e : S / s' * (s' / s - 1) = S / s - S / s' := by field_simp
  rw [e] at h'
  linarith

theorem ratio_opt {p S G s : ℝ} (hp : 0 < p) (hS : 0 ≤ S) (hG : 0 < G) (hs : G ≤ s) :
    p * log (max G (S / p) / G) + S / max G (S / p) ≤ p * log (s / G) + S / s := by
  have hm : 0 < max G (S / p) := lt_max_of_lt_left hG
  have hs0 : 0 < s := hG.trans_le hs
  have h := ratio_gain (p := p) hS hG hs0 hm
  have key : 0 ≤ (p - S / max G (S / p)) * log (s / max G (S / p)) := by
    have k1 : S / max G (S / p) ≤ p := by
      rw [div_le_iff₀ hm]
      have := (div_le_iff₀ hp).1 (le_max_right G (S / p))
      linarith
    rcases le_total (max G (S / p)) s with l | l
    · exact mul_nonneg (by linarith) (log_nonneg ((one_le_div hm).2 l))
    · rcases le_total (S / p) G with u | u
      · rw [max_eq_left u] at l ⊢
        have : s = G := le_antisymm l hs
        rw [this, div_self hG.ne', log_one, mul_zero]
      · rw [max_eq_right u]
        rcases hS.eq_or_lt with z | z
        · rw [← z, zero_div] at u; linarith
        · have : S / (S / p) = p := by field_simp
          rw [this, sub_self, zero_mul]
  linarith

end
end Half

