import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
/-! Parameters of Section 2, Lemma 3 (displays (2) and (3)) and the constants used later.
Everything is a function of a natural number `d`; the estimates assume `47 ≤ Real.log d`. -/

namespace Half
namespace Par
noncomputable section
open Finset

/-- d^(1/4) -/
def t (d : ℕ) : ℝ := (d : ℝ) ^ ((1 : ℝ) / 4)
def eps (d : ℕ) : ℝ := 40 * Real.log d / t d
def K (d : ℕ) : ℝ := t d ^ 3
def W (d : ℕ) : ℝ := 70 * eps d * d
/-- radii; r 0 = 1 is the r_0 of Lemma 8, r 1 = ceil (4 t), r (i+1) = r i ^ 2 for i ≥ 1 -/
def r (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => ⌈4 * t d⌉₊
  | i + 2 => r d (i + 1) ^ 2
def D (d i : ℕ) : ℕ := (d + 1) ^ r d i
def A (d i : ℕ) : ℝ := Real.log (D d i)
def h (d i : ℕ) : ℝ := eps d / (2 * (i : ℝ) ^ 2)
def g (d i : ℕ) : ℝ := h d i * r d i / 4
def G (d i : ℕ) : ℝ := Real.exp (g d i)
def eta (d i : ℕ) : ℝ := eps d / 2 ^ i
/-- L 1 = 1 (lemma L_one), L i = (∏_{1 ≤ j ≤ i-2} D j) / G (i-1) for i ≥ 2 -/
def L (d i : ℕ) : ℝ := (∏ j ∈ Icc 1 (i - 2), (D d j : ℝ)) / G d (i - 1)
def a (d i : ℕ) : ℝ := 4 * L d i / eps d
def b (d i : ℕ) : ℝ := 8 * L d i / eta d i
/-- h_* of Lemma 6 at depth m -/
def hs (d m : ℕ) : ℝ := eps d * Real.log 2 / (8 * ((m : ℝ) + 1) ^ 2 * A d (m + 1))
/-- the cap (20) of Lemma 8 at depth m -/
def cap (d m : ℕ) : ℝ := 8 / (d * eps d * hs d m ^ 2)
/-- the threshold Q_i of Lemma 8 -/
def Q (d i : ℕ) : ℝ := 32 / (eps d * d * h d i ^ 2)


/-! ### Enclosures of exp -/

lemma exp_low : (126000 : ℝ) < Real.exp (47 / 4) := by
  have h : (126000 : ℝ) ^ 4 < Real.exp (47 / 4) ^ 4 := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (47 / 4) = ((47 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    calc (126000 : ℝ) ^ 4 < 2.7182818283 ^ 47 := by norm_num
      _ < Real.exp 1 ^ 47 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le h

lemma exp_high : Real.exp (47 / 4) < 131600 := by
  have h : Real.exp (47 / 4) ^ 4 < (131600 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (47 / 4) = ((47 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    calc Real.exp 1 ^ 47 < 2.7182818286 ^ 47 :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < (131600 : ℝ) ^ 4 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h

lemma log2_low : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
lemma log2_high : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]

lemma t_pos {d : ℕ} (hd : 0 < d) : 0 < t d := Real.rpow_pos_of_pos (by exact_mod_cast hd) _

lemma t_pow_four (d : ℕ) : t d ^ 4 = d := by
  unfold t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

lemma t_pow_three (d : ℕ) : t d ^ 3 = (d : ℝ) ^ ((3 : ℝ) / 4) := by
  unfold t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  norm_num

lemma t_eq_exp {d : ℕ} (hd : 0 < d) : t d = Real.exp (Real.log d / 4) := by
  unfold t
  rw [Real.rpow_def_of_pos (by exact_mod_cast hd)]
  congr 1
  ring

/-- `exp (x/4) ≤ 2800 x` on `[1/2, 47]`, by convexity from the two ends -/
lemma exp_quarter {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 47) : Real.exp (x / 4) ≤ 2800 * x := by
  have e1 : Real.exp (1 / 8) ≤ 1400 := by
    have := Real.exp_le_exp.2 (show (1 / 8 : ℝ) ≤ 1 by norm_num)
    linarith [Real.exp_one_lt_d9]
  have n1 : 0 ≤ (47 - x) / (93 / 2) := by apply div_nonneg <;> linarith
  have n2 : 0 ≤ (x - 1 / 2) / (93 / 2) := by apply div_nonneg <;> linarith
  have c := convexOn_exp.2 (Set.mem_univ (1 / 8 : ℝ)) (Set.mem_univ (47 / 4 : ℝ))
    n1 n2 (by ring)
  simp only [smul_eq_mul] at c
  rw [show (47 - x) / (93 / 2) * (1 / 8) + (x - 1 / 2) / (93 / 2) * (47 / 4) = x / 4 by ring] at c
  have m1 := mul_le_mul_of_nonneg_left e1 n1
  have m2 := mul_le_mul_of_nonneg_left exp_high.le n2
  linarith

/-- the trivial range of the theorem -/
theorem trivial_range {d : ℕ} (h2 : 2 ≤ d) (hd : Real.log d ≤ 47) :
    (d : ℝ) ≤ 2800 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.log d := by
  have hd0 : 0 < d := by omega
  have l : 1 / 2 ≤ Real.log d := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ d by exact_mod_cast h2)
    linarith [log2_low]
  have h := exp_quarter l hd
  rw [← t_eq_exp hd0] at h
  rw [← t_pow_three]
  have h' := mul_le_mul_of_nonneg_left h (pow_pos (t_pos hd0) 3).le
  have e := t_pow_four d
  have : t d ^ 3 * t d = t d ^ 4 := by ring
  linarith

/-- the side remark of Section 2: `min (d, W) ≤ 70 d^(3/4) (log d)^2` for every `d ≥ 2` -/
theorem side_range {d : ℕ} (h2 : 2 ≤ d) :
    min (d : ℝ) (2800 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.log d)
      ≤ 70 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.log d ^ 2 := by
  have hd0 : 0 < d := by omega
  have p := pow_pos (t_pos hd0) 3
  have l : 1 / 2 ≤ Real.log d := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ d by exact_mod_cast h2)
    linarith [log2_low]
  rw [← t_pow_three]
  rcases le_total (Real.log d) 40 with hx | hx
  · refine (min_le_left _ _).trans ?_
    set x := Real.log d
    have e1 : Real.exp (1 / 16) ≤ 4 := by
      have := Real.exp_le_exp.2 (show (1 / 16 : ℝ) ≤ 1 by norm_num)
      linarith [Real.exp_one_lt_d9]
    have e2 : Real.exp 5 ≤ 320 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc _ ≤ (3 : ℝ) ^ 5 :=
            pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 5
        _ ≤ 320 := by norm_num
    have n1 : 0 ≤ (40 - x) / (79 / 2) := by apply div_nonneg <;> linarith
    have n2 : 0 ≤ (x - 1 / 2) / (79 / 2) := by apply div_nonneg <;> linarith
    have c := convexOn_exp.2 (Set.mem_univ (1 / 16 : ℝ)) (Set.mem_univ (5 : ℝ)) n1 n2 (by ring)
    simp only [smul_eq_mul] at c
    rw [show (40 - x) / (79 / 2) * (1 / 16) + (x - 1 / 2) / (79 / 2) * 5 = x / 8 by ring] at c
    have m1 := mul_le_mul_of_nonneg_left e1 n1
    have m2 := mul_le_mul_of_nonneg_left e2 n2
    have k : Real.exp (x / 8) ≤ 8 * x := by linarith
    have k2 := pow_le_pow_left₀ (Real.exp_pos _).le k 2
    have tx : t d = Real.exp (x / 8) ^ 2 := by
      rw [t_eq_exp hd0, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← tx] at k2
    have k3 := mul_le_mul_of_nonneg_left (show t d ≤ 70 * x ^ 2 by nlinarith [sq_nonneg x]) p.le
    have := t_pow_four d
    have e : t d ^ 3 * t d = t d ^ 4 := by ring
    linarith
  · refine (min_le_right _ _).trans ?_
    have := mul_le_mul_of_nonneg_left hx (show 0 ≤ 70 * t d ^ 3 * Real.log d by
      exact mul_nonneg (by linarith) (by linarith))
    linarith

theorem W_eq (d : ℕ) : W d = 2800 * (d : ℝ) ^ ((3 : ℝ) / 4) * Real.log d := by
  rw [← t_pow_three]
  unfold W eps
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  · have := t_pos h
    rw [← t_pow_four d, t_pow_four d]
    nth_rewrite 2 [← t_pow_four d]
    field_simp
    ring

lemma r_succ (d : ℕ) {i : ℕ} (hi : 1 ≤ i) : r d (i + 1) = r d i ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

lemma r_succ_real (d : ℕ) {i : ℕ} (hi : 1 ≤ i) : (r d (i + 1) : ℝ) = (r d i : ℝ) ^ 2 := by
  rw [r_succ d hi]; push_cast; rfl

lemma r_zero (d : ℕ) : r d 0 = 1 := rfl
lemma r_one (d : ℕ) : r d 1 = ⌈4 * t d⌉₊ := rfl

lemma r_one_low (d : ℕ) : 4 * t d ≤ r d 1 := by rw [r_one]; exact Nat.le_ceil _

lemma D_pos (d i : ℕ) : 0 < D d i := pow_pos (Nat.succ_pos d) _

lemma A_eq (d i : ℕ) : A d i = r d i * Real.log (d + 1) := by
  unfold A D
  push_cast
  rw [Real.log_pow]

lemma D_eq (d i : ℕ) : (D d i : ℝ) = Real.exp (A d i) := by
  unfold A
  rw [Real.exp_log (by exact_mod_cast D_pos d i)]

lemma G_pos (d i : ℕ) : 0 < G d i := Real.exp_pos _

lemma L_one (d : ℕ) : L d 1 = 1 := by simp [L, G, g, h]

lemma L_pos (d i : ℕ) : 0 < L d i :=
  div_pos (prod_pos fun j _ => by exact_mod_cast D_pos d j) (G_pos d _)

variable {d : ℕ} (hd : 47 ≤ Real.log d)
include hd

lemma d_pos : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp at hd; linarith
  · exact h

/-- tangent of `exp (x/4)` at 47 -/
lemma t_low : 126000 * (1 + (Real.log d - 47) / 4) ≤ t d := by
  rw [t_eq_exp (d_pos hd), show Real.log d / 4 = 47 / 4 + (Real.log d - 47) / 4 by ring,
    Real.exp_add]
  have h := Real.add_one_le_exp ((Real.log d - 47) / 4)
  exact mul_le_mul exp_low.le (by linarith) (by linarith) (Real.exp_pos _).le

theorem t_gt : 100000 < t d := by linarith [t_low hd]

lemma ell_t : 2560 * Real.log d < t d := by linarith [t_low hd]

theorem eps_pos : 0 < eps d := div_pos (by linarith) (by linarith [t_gt hd])

theorem eps_lt : eps d < 1 / 64 := by
  unfold eps
  rw [div_lt_iff₀ (by linarith [t_gt hd])]
  linarith [ell_t hd]

lemma eps_t : eps d * t d = 40 * Real.log d := by
  unfold eps
  have := t_gt hd
  field_simp

lemma r_one_high : (r d 1 : ℝ) ≤ 4.1 * t d := by
  rw [r_one]
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * t d by linarith [t_gt hd])
  linarith [t_gt hd]

lemma lam_low : 1 ≤ Real.log ((d : ℝ) + 1) := by
  have := Real.log_le_log (show (0 : ℝ) < d by exact_mod_cast d_pos hd)
    (show (d : ℝ) ≤ d + 1 by linarith)
  linarith

lemma lam_high : Real.log ((d : ℝ) + 1) ≤ 1.1 * Real.log d := by
  have p : (1 : ℝ) ≤ d := by exact_mod_cast d_pos hd
  have := Real.log_le_log (by linarith) (show (d : ℝ) + 1 ≤ 2 * d by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at this
  linarith [log2_high]

/-! ### Growth of the radii, display (2) -/

lemma r_big {i : ℕ} (hi : 1 ≤ i) : (400000 : ℝ) ≤ r d i := by
  induction i, hi using Nat.le_induction with
  | base => linarith [r_one_low d, t_gt hd]
  | succ i hi ih => rw [r_succ_real d hi]; nlinarith

lemma r_index {i : ℕ} (hi : 1 ≤ i) : (i : ℝ) + 1 ≤ r d i := by
  induction i, hi using Nat.le_induction with
  | base => push_cast; linarith [r_big hd le_rfl]
  | succ i hi ih =>
    have := r_big hd hi
    rw [r_succ_real d hi]; push_cast; nlinarith

lemma r_four_pow {i : ℕ} (hi : 1 ≤ i) : (4 : ℝ) ^ i ≤ r d i := by
  induction i, hi using Nat.le_induction with
  | base => linarith [r_big hd le_rfl]
  | succ i hi ih =>
    have := r_big hd hi
    rw [r_succ_real d hi, pow_succ]; nlinarith

lemma r_double {i : ℕ} (hi : 1 ≤ i) : 2 * r d (i - 1) ≤ r d i := by
  rcases hi.eq_or_lt with h | h
  · subst h
    have := r_big hd le_rfl
    have h2 : (2 : ℝ) ≤ r d 1 := by linarith
    simpa [r_zero] using (by exact_mod_cast h2 : 2 ≤ r d 1)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have b := r_big hd hk
    have : 2 * (r d k : ℝ) ≤ r d (k + 1) := by rw [r_succ_real d hk]; nlinarith
    exact_mod_cast this

lemma eps_r_low : 160 * Real.log d ≤ eps d * r d 1 := by
  have := mul_le_mul_of_nonneg_left (r_one_low d) (eps_pos hd).le
  linarith [eps_t hd]

lemma h_pos {i : ℕ} (hi : 1 ≤ i) : 0 < h d i := by
  have : (0 : ℝ) < i := by exact_mod_cast hi
  exact div_pos (eps_pos hd) (by positivity)

lemma h_le {i : ℕ} (hi : 1 ≤ i) : h d i ≤ 1 / 128 := by
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [eps_lt hd]

omit hd in
lemma g_eq (i : ℕ) : g d i = eps d * r d i / (8 * (i : ℝ) ^ 2) := by
  unfold g h
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp
  · have : (0 : ℝ) < i := by exact_mod_cast h
    field_simp
    ring

lemma g_step {i : ℕ} (hi : 1 ≤ i) : 2 * g d i ≤ g d (i + 1) := by
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have rb := r_big hd hi
  have e := eps_pos hd
  rw [g_eq, g_eq, r_succ_real d hi, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have k : 2 * ((i : ℝ) + 1) ^ 2 ≤ r d i * (i : ℝ) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left k (show 0 ≤ 8 * (eps d * r d i) by positivity)
  linarith

lemma g_log {i : ℕ} (hi : 1 ≤ i) : 40 * Real.log (r d i) ≤ g d i := by
  induction i, hi using Nat.le_induction with
  | base =>
    have t1 := t_gt hd
    have b := r_big hd (le_refl 1)
    have u : (r d 1 : ℝ) ≤ t d ^ 2 := by nlinarith [r_one_high hd]
    have l := Real.log_le_log (by linarith) u
    rw [Real.log_pow, t_eq_exp (d_pos hd), Real.log_exp] at l
    rw [g_eq]
    push_cast at l ⊢
    linarith [eps_r_low hd]
  | succ i hi ih =>
    rw [r_succ_real d hi, Real.log_pow]
    push_cast
    linarith [g_step hd hi]

/-- display (2) -/
theorem growth {i : ℕ} (hi : 1 ≤ i) : (r d i : ℝ) ^ 40 ≤ G d i ∧ G d i ≤ D d i := by
  have rb := r_big hd hi
  constructor
  · rw [G, ← Real.exp_log (show (0 : ℝ) < r d i by linarith), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast g_log hd hi)
  · rw [D_eq, G]
    refine Real.exp_le_exp.2 ?_
    rw [A_eq]
    have h1 := h_le hd hi
    have h0 := h_pos hd hi
    have lb := lam_low hd
    unfold g
    nlinarith

/-! ### Sizes of the A and the L -/

lemma A_low (i : ℕ) : (r d i : ℝ) ≤ A d i := by
  rw [A_eq]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) (lam_low hd)

lemma A_pos {i : ℕ} (hi : 1 ≤ i) : 0 < A d i := by linarith [r_big hd hi, A_low hd i]

lemma A_one : A d 1 ≤ 5 * t d * Real.log d := by
  rw [A_eq]
  have t1 := t_gt hd
  have := mul_le_mul (r_one_high hd) (lam_high hd) (by linarith [lam_low hd]) (by linarith)
  nlinarith

/-- `A_(i+1) ≤ r_i^3` -/
lemma A_succ {i : ℕ} (hi : 1 ≤ i) : A d (i + 1) ≤ (r d i : ℝ) ^ 3 := by
  rw [A_eq, r_succ_real d hi]
  have l : Real.log ((d : ℝ) + 1) ≤ r d i := by
    have r1 : (r d 1 : ℝ) ≤ r d i := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih => rw [r_succ_real d hi]; nlinarith [r_big hd hi]
    linarith [lam_high hd, ell_t hd, r_one_low d]
  nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (r d i : ℝ))]

lemma sum_r {m : ℕ} (hm : 1 ≤ m) : ∑ j ∈ Icc 1 m, (r d j : ℝ) ≤ 2 * r d m := by
  induction m, hm using Nat.le_induction with
  | base => simp; linarith
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := r_big hd hm
    rw [r_succ_real d hm]
    nlinarith

lemma eps_r {m : ℕ} (hm : 1 ≤ m) : 40 * Real.log d * ((m : ℝ) + 1) ^ 2 ≤ eps d * r d m := by
  induction m, hm using Nat.le_induction with
  | base => push_cast; linarith [eps_r_low hd]
  | succ m hm ih =>
    have b := r_big hd hm
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have k : ((m : ℝ) + 1 + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * r d m := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left k (show 0 ≤ 40 * Real.log d by linarith)
    have k2 := mul_le_mul_of_nonneg_right ih (show 0 ≤ (r d m : ℝ) by linarith)
    rw [r_succ_real d hm]
    push_cast
    nlinarith

lemma prod_D {m : ℕ} (hm : 1 ≤ m) :
    ∏ j ∈ Icc 1 m, (D d j : ℝ) ≤ Real.exp (g d (m + 1) / 2) := by
  have e : ∏ j ∈ Icc 1 m, (D d j : ℝ) = Real.exp (∑ j ∈ Icc 1 m, A d j) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun j _ => D_eq d j
  rw [e]
  refine Real.exp_le_exp.2 ?_
  simp only [A_eq]
  rw [← sum_mul]
  have s := mul_le_mul (sum_r hd hm) (lam_high hd) (by linarith [lam_low hd])
    (by linarith [r_big hd hm])
  have g5 : 5 * Real.log d * r d m ≤ g d (m + 1) := by
    rw [g_eq, r_succ_real d hm, le_div_iff₀ (by positivity)]
    push_cast
    have := mul_le_mul_of_nonneg_right (eps_r hd hm) (show 0 ≤ (r d m : ℝ) by linarith [r_big hd hm])
    nlinarith
  have : 0 ≤ Real.log d * r d m := mul_nonneg (by linarith) (by linarith [r_big hd hm])
  nlinarith

/-- `L_(k+1) ≤ r_k^(-20)` -/
lemma L_succ {k : ℕ} (hk : 1 ≤ k) : L d (k + 1) * (r d k : ℝ) ^ 20 ≤ 1 := by
  have rb := r_big hd hk
  have gr := (growth hd hk).1
  have half : (r d k : ℝ) ^ 20 ≤ Real.exp (g d k / 2) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]
    calc ((r d k : ℝ) ^ 20) ^ 2 = (r d k : ℝ) ^ 40 := by ring
      _ ≤ G d k := gr
      _ = _ := by unfold G; congr 1; push_cast; ring
  have P : ∏ j ∈ Icc 1 (k - 1), (D d j : ℝ) ≤ Real.exp (g d k / 2) := by
    rcases hk.eq_or_lt with h | h
    · subst h
      have : 0 ≤ g d 1 := by rw [g_eq]; have := eps_pos hd; positivity
      simpa using (by linarith : 0 ≤ g d 1 / 2)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      exact prod_D hd (by omega)
  unfold L
  rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega, div_mul_eq_mul_div,
    div_le_one (G_pos d k)]
  calc _ ≤ Real.exp (g d k / 2) * Real.exp (g d k / 2) :=
        mul_le_mul P half (by positivity) (Real.exp_pos _).le
    _ = G d k := by rw [← Real.exp_add]; unfold G; congr 1; ring

/-! ### Display (3) -/

lemma d_eps2 : (d : ℝ) * eps d ^ 2 = 1600 * t d ^ 2 * Real.log d ^ 2 := by
  calc (d : ℝ) * eps d ^ 2 = t d ^ 2 * (eps d * t d) ^ 2 := by rw [← t_pow_four d]; ring
    _ = _ := by rw [eps_t hd]; ring

/-- the first part of (3) cleared of denominators -/
lemma price_core {i : ℕ} (hi : 1 ≤ i) :
    32 * (i : ℝ) ^ 2 * L d i * A d i * (2 + A d i) ≤ d * eps d ^ 2 * Real.log 2 := by
  have t1 := t_gt hd
  have tl : 1 ≤ t d * Real.log d := by nlinarith
  rw [d_eps2 hd]
  rcases hi.eq_or_lt with h | h
  · subst h
    have a1 := A_one hd
    have a0 := A_pos hd (le_refl 1)
    have m := mul_le_mul a1 (show 2 + A d 1 ≤ 6 * t d * Real.log d by nlinarith)
      (by linarith) (by nlinarith)
    rw [L_one]
    have p : 0 ≤ t d ^ 2 * Real.log d ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left log2_low.le p
    push_cast
    nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have rb := r_big hd hk
    set R : ℝ := ((r d k : ℕ) : ℝ)
    have R1 : 1 ≤ R := by linarith
    have a0 := A_pos hd hi
    have aR : A d (k + 1) ≤ R ^ 3 := A_succ hd hk
    have l0 := L_pos d (k + 1)
    have lR : L d (k + 1) * R ^ 20 ≤ 1 := L_succ hd hk
    have kR : ((k + 1 : ℕ) : ℝ) ≤ R := by push_cast; exact r_index hd hk
    have k2 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) kR 2
    have R3 : 2 ≤ R ^ 3 := by
      have := pow_le_pow_right₀ R1 (show 1 ≤ 3 by norm_num)
      linarith
    have m1 : A d (k + 1) * (2 + A d (k + 1)) ≤ R ^ 3 * (2 * R ^ 3) :=
      mul_le_mul aR (by linarith) (by linarith) (by positivity)
    have m2 : ((k + 1 : ℕ) : ℝ) ^ 2 * (A d (k + 1) * (2 + A d (k + 1)))
        ≤ R ^ 2 * (R ^ 3 * (2 * R ^ 3)) := mul_le_mul k2 m1 (by positivity) (by positivity)
    have m3 := mul_le_mul_of_nonneg_left m2 l0.le
    have m4 : L d (k + 1) * (R ^ 2 * (R ^ 3 * (2 * R ^ 3))) ≤ 2 := by
      have : R ^ 8 ≤ R ^ 20 := pow_le_pow_right₀ R1 (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left this l0.le]
    have rhs : 64 ≤ 1600 * t d ^ 2 * Real.log d ^ 2 * Real.log 2 := by
      have q : 1 ≤ (t d * Real.log d) ^ 2 := one_le_pow₀ tl
      nlinarith [log2_low]
    nlinarith

/-- display (3), first part -/
theorem price {i : ℕ} (hi : 1 ≤ i) :
    a d i * (2 + A d i) ≤ eps d * d * Real.log 2 / (8 * (i : ℝ) ^ 2 * A d i) := by
  have i1 : (0 : ℝ) < i := by exact_mod_cast hi
  have e := eps_pos hd
  have a0 := A_pos hd hi
  rw [le_div_iff₀ (by positivity)]
  unfold a
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ e]
  linarith [price_core hd hi]

omit hd in
lemma a_mul_eps (he : 0 < eps d) (i : ℕ) : a d i * eps d = 4 * L d i := by
  unfold a; field_simp

omit hd in
lemma b_mul_eta (he : 0 < eps d) (i : ℕ) : b d i * eta d i = 8 * L d i := by
  unfold b eta; field_simp

omit hd in
lemma b_eq (he : 0 < eps d) (i : ℕ) : b d i = 2 ^ (i + 1) * a d i := by
  unfold a b eta; field_simp; ring

lemma a_pos (i : ℕ) : 0 < a d i :=
  div_pos (mul_pos (by norm_num) (L_pos d i)) (eps_pos hd)

lemma eta_pos (i : ℕ) : 0 < eta d i := div_pos (eps_pos hd) (by positivity)

lemma b_pos (i : ℕ) : 0 < b d i :=
  div_pos (mul_pos (by norm_num) (L_pos d i)) (eta_pos hd i)

lemma eta_lt (i : ℕ) : eta d i < 1 / 64 :=
  (div_le_self (eps_pos hd).le (one_le_pow₀ (by norm_num))).trans_lt (eps_lt hd)

/-- one term of the sum in (3) -/
lemma price_term {j : ℕ} (hj : 1 ≤ j) :
    b d j * (1 + A d j) ≤ eps d * d / 4 * (1 / 2) ^ j := by
  have i1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj)
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  have a0 := A_pos hd hj
  have A4 : (4 : ℝ) ^ j ≤ A d j := (r_four_pow hd hj).trans (A_low hd j)
  have p := price hd hj
  have q : eps d * d * Real.log 2 / (8 * (j : ℝ) ^ 2 * A d j) ≤ eps d * d / (8 * 4 ^ j) := by
    refine div_le_div₀ e.le ?_ (by positivity) ?_
    · nlinarith [log2_high]
    · refine mul_le_mul ?_ A4 (by positivity) (by positivity)
      linarith
  have s : a d j * (1 + A d j) ≤ eps d * d / (8 * 4 ^ j) := by
    have := mul_le_mul_of_nonneg_left (show 1 + A d j ≤ 2 + A d j by linarith) (a_pos hd j).le
    linarith
  rw [b_eq (eps_pos hd), mul_assoc]
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
  have f : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  rw [f, one_div, inv_pow]
  field_simp
  ring

omit hd in
lemma sum_half (M : ℕ) : ∑ j ∈ Icc 1 M, ((1 : ℝ) / 2) ^ j = 1 - (1 / 2) ^ M := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih]; ring

/-- display (3), second part, for every finite sum -/
theorem price_sum (M : ℕ) : ∑ j ∈ Icc 1 M, b d j * (1 + A d j) ≤ eps d * d / 4 := by
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  calc _ ≤ ∑ j ∈ Icc 1 M, eps d * d / 4 * (1 / 2) ^ j :=
        sum_le_sum fun j hj => price_term hd (mem_Icc.1 hj).1
    _ = eps d * d / 4 * (1 - (1 / 2) ^ M) := by rw [← mul_sum, sum_half]
    _ ≤ eps d * d / 4 := by
        have : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
        nlinarith

/-! ### The constants of Sections 5 and 6 -/

theorem K_eps : 32 ≤ K d * eps d ^ 3 := by
  have : K d * eps d ^ 3 = (40 * Real.log d) ^ 3 := by rw [← eps_t hd]; unfold K; ring
  rw [this]
  calc (32 : ℝ) ≤ (40 * 47) ^ 3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3

theorem d_eps4 : 16 ≤ d * eps d ^ 4 := by
  have : d * eps d ^ 4 = (40 * Real.log d) ^ 4 := by
    rw [← eps_t hd]; nth_rewrite 1 [← t_pow_four d]; ring
  rw [this]
  calc (16 : ℝ) ≤ (40 * 47) ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 4

theorem d_eps6 : 1024 ≤ (d : ℝ) ^ 2 * eps d ^ 6 := by
  have : (d : ℝ) ^ 2 * eps d ^ 6 = t d ^ 2 * (40 * Real.log d) ^ 6 := by
    rw [← eps_t hd]; nth_rewrite 1 [← t_pow_four d]; ring
  rw [this]
  calc (1024 : ℝ) ≤ 1 * (40 * 47) ^ 6 := by norm_num
    _ ≤ _ := mul_le_mul (one_le_pow₀ (by linarith [t_gt hd]))
      (pow_le_pow_left₀ (by norm_num) (by linarith) 6) (by norm_num) (by positivity)

theorem eps_d : 4 ≤ eps d * d := by
  have h4 := d_eps4 hd
  have e := eps_pos hd
  have e1 : eps d ^ 3 ≤ 1 := pow_le_one₀ e.le (by linarith [eps_lt hd])
  have d0 : 0 ≤ eps d * (d : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e1 d0]

/-- electrical part of the starting cost -/
theorem K_cost : K d * (1 + Real.log (d + 1)) ≤ eps d * d / 4 := by
  have t1 := t_gt hd
  have e : eps d * d = K d * (40 * Real.log d) := by
    rw [← eps_t hd]; nth_rewrite 1 [← t_pow_four d]; unfold K; ring
  have k : 0 < K d := by unfold K; positivity
  rw [e]
  have := mul_le_mul_of_nonneg_left
    (show 1 + Real.log ((d : ℝ) + 1) ≤ 10 * Real.log d by linarith [lam_high hd]) k.le
  linarith

lemma hs_pos (m : ℕ) : 0 < hs d m := by
  have := A_pos hd (show 1 ≤ m + 1 by omega)
  have := eps_pos hd
  have := log2_low
  unfold hs
  exact div_pos (mul_pos (eps_pos hd) (by linarith)) (by positivity)

/-- the cap against the seed (21), cleared of denominators -/
lemma cap_lt {m : ℕ} {X : ℝ}
    (h : 4096 * ((m : ℝ) + 1) ^ 4 * A d (m + 1) ^ 2
      < (d : ℝ) ^ 2 * eps d ^ 6 * Real.log 2 ^ 2 * X) :
    cap d m < d * eps d ^ 3 / 8 * X := by
  have a0 := A_pos hd (show 1 ≤ m + 1 by omega)
  have e := eps_pos hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast d_pos hd
  have l2 : 0 < Real.log 2 := by linarith [log2_low]
  have : cap d m = 512 * ((m : ℝ) + 1) ^ 4 * A d (m + 1) ^ 2 / (d * eps d ^ 3 * Real.log 2 ^ 2) := by
    unfold cap hs
    field_simp
    norm_num
  rw [this, div_lt_iff₀ (by positivity)]
  linarith

/-- depth zero in Lemma 8 -/
theorem cap_zero : cap d 0 < d * eps d ^ 3 / 8 := by
  have t1 := t_gt hd
  have a0 := A_pos hd (le_refl 1)
  have e := eps_pos hd
  have l2 := log2_low
  have k : 64 * A d 1 < d * eps d ^ 3 * Real.log 2 := by
    have q : d * eps d ^ 3 = t d * (40 * Real.log d) ^ 3 := by
      rw [← eps_t hd]; nth_rewrite 1 [← t_pow_four d]; ring
    rw [q]
    have p : 0 < t d * Real.log d := mul_pos (by linarith) (by linarith)
    have s : 47 ^ 2 ≤ Real.log d ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
    have s1 := mul_le_mul_of_nonneg_left s p.le
    have s2 : 0 ≤ t d * Real.log d ^ 3 := mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
    have s3 := mul_le_mul_of_nonneg_left l2.le s2
    nlinarith [A_one hd]
  have k2 := pow_lt_pow_left₀ k (by positivity) (show 2 ≠ 0 by norm_num)
  have := cap_lt hd (m := 0) (X := 1) (by push_cast; simp only [zero_add]; nlinarith)
  linarith

/-- positive depth in Lemma 8 -/
theorem cap_pos {m : ℕ} (hm : 1 ≤ m) : cap d m < d * eps d ^ 3 / 8 * G d m := by
  apply cap_lt hd
  have rb := r_big hd hm
  have gr := (growth hd hm).1
  have aR := A_succ hd hm
  have mR := r_index hd hm
  have a0 := A_pos hd (show 1 ≤ m + 1 by omega)
  set R : ℝ := ((r d m : ℕ) : ℝ)
  have R1 : 1 ≤ R := by linarith
  have q1 : ((m : ℝ) + 1) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (by positivity) mR 4
  have q2 : A d (m + 1) ^ 2 ≤ (R ^ 3) ^ 2 := pow_le_pow_left₀ a0.le aR 2
  have q3 : ((m : ℝ) + 1) ^ 4 * A d (m + 1) ^ 2 ≤ R ^ 4 * (R ^ 3) ^ 2 :=
    mul_le_mul q1 q2 (by positivity) (by positivity)
  have l2 : (4 / 9 : ℝ) ≤ Real.log 2 ^ 2 := by nlinarith [log2_low]
  have q4 : 1024 * (4 / 9) ≤ (d : ℝ) ^ 2 * eps d ^ 6 * Real.log 2 ^ 2 :=
    mul_le_mul (d_eps6 hd) l2 (by norm_num) (by linarith [d_eps6 hd])
  have q5 := mul_le_mul q4 gr (by positivity) (by linarith)
  have q6 : R ^ 11 ≤ R ^ 40 := pow_le_pow_right₀ R1 (by norm_num)
  have q7 : 400000 * R ^ 10 ≤ R ^ 11 := by
    have := mul_le_mul_of_nonneg_right rb (show 0 ≤ R ^ 10 by positivity)
    calc _ ≤ R * R ^ 10 := this
      _ = _ := by ring
  have q8 : 0 < R ^ 10 := by positivity
  nlinarith

theorem Q_one : Q d 1 ≤ d * eps d ^ 3 / 8 := by
  have e := eps_pos hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast d_pos hd
  have : Q d 1 = 128 / (eps d ^ 3 * d) := by
    unfold Q h; push_cast; field_simp; norm_num
  rw [this, div_le_iff₀ (by positivity)]
  linarith [d_eps6 hd]

theorem Q_succ {i : ℕ} (hi : 1 ≤ i) : Q d (i + 1) ≤ Q d i * G d i := by
  have e := eps_pos hd
  have d0 : (0 : ℝ) < d := by exact_mod_cast d_pos hd
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have qe : ∀ x : ℝ, 0 < x → 32 / (eps d * d * (eps d / (2 * x ^ 2)) ^ 2)
      = 128 * x ^ 4 / (eps d ^ 3 * d) := by
    intro x hx; field_simp; norm_num
  have G16 : 16 ≤ G d i := by
    have g1 := (growth hd hi).1
    have rb := r_big hd hi
    have := pow_le_pow_right₀ (show 1 ≤ (r d i : ℝ) by linarith) (show 1 ≤ 40 by norm_num)
    linarith
  unfold Q h
  rw [qe _ (by positivity), qe _ (by positivity), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have k : ((i : ℝ) + 1) ^ 4 ≤ (2 * i) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have := mul_le_mul_of_nonneg_left G16 (show 0 ≤ 128 * (i : ℝ) ^ 4 by positivity)
  push_cast
  nlinarith

/-- the `r_i - r_(i-1)` steps with factor `1/(1 - h_i/2)` give at least `G_i` -/
theorem shell_growth {i : ℕ} (hi : 1 ≤ i) :
    G d i * (1 - h d i / 2) ^ (r d i - r d (i - 1)) ≤ 1 := by
  have h0 := h_pos hd hi
  have h1 := h_le hd hi
  have db := r_double hd hi
  have n : (r d i : ℝ) / 2 ≤ ((r d i - r d (i - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : 2 * (r d (i - 1) : ℝ) ≤ r d i := by exact_mod_cast db
    linarith
  have s : (1 - h d i / 2) ^ (r d i - r d (i - 1))
      ≤ Real.exp (-(h d i / 2)) ^ (r d i - r d (i - 1)) :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(h d i / 2))]) _
  refine (mul_le_mul_of_nonneg_left s (G_pos d i).le).trans ?_
  rw [← Real.exp_nat_mul]
  unfold G
  rw [← Real.exp_add, Real.exp_le_one_iff]
  unfold g
  nlinarith

/-- growth of the mass of a ball in Lemma 7 -/
theorem ball_growth {i : ℕ} (hi : 1 ≤ i) : G d i ≤ (1 + h d i) ^ r d i := by
  have h0 := h_pos hd hi
  have h1 := h_le hd hi
  have s : Real.exp (h d i / 4) ≤ 1 + h d i := by
    have := Real.add_one_le_exp (-(h d i / 4))
    have p := Real.exp_pos (h d i / 4)
    have m : Real.exp (h d i / 4) * Real.exp (-(h d i / 4)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left this p.le]
  calc G d i = Real.exp (h d i / 4) ^ r d i := by
        rw [← Real.exp_nat_mul]; unfold G g; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le s _

/-- the total loss in Lemma 7 -/
theorem loss (m : ℕ) :
    (1 - 2 * eps d) * ((1 + eps d) * ∏ i ∈ Icc 1 m, (1 + eta d i)) ≤ 1 := by
  have e := eps_pos hd
  have p : ∏ i ∈ Icc 1 m, (1 + eta d i) ≤ Real.exp (eps d) := by
    calc _ ≤ ∏ i ∈ Icc 1 m, Real.exp (eta d i) :=
          prod_le_prod₀ (fun i _ => by linarith [eta_pos hd i])
            fun i _ => by linarith [Real.add_one_le_exp (eta d i)]
      _ = Real.exp (∑ i ∈ Icc 1 m, eta d i) := (Real.exp_sum _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have : ∑ i ∈ Icc 1 m, eta d i = eps d * (1 - (1 / 2) ^ m) := by
            rw [← sum_half, mul_sum]
            exact sum_congr rfl fun i _ => by unfold eta; rw [one_div, inv_pow]; rfl
          rw [this]
          have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
          nlinarith
  have q0 : 0 ≤ ∏ i ∈ Icc 1 m, (1 + eta d i) :=
    prod_nonneg fun i _ => by linarith [eta_pos hd i]
  have q := mul_le_mul (show 1 + eps d ≤ Real.exp (eps d) by
    linarith [Real.add_one_le_exp (eps d)]) p q0 (Real.exp_pos _).le
  have s := mul_le_mul (show 1 - 2 * eps d ≤ Real.exp (-(2 * eps d)) by
    linarith [Real.add_one_le_exp (-(2 * eps d))]) q (by positivity) (Real.exp_pos _).le
  refine s.trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]
  ring

/-! ### Further consequences used in Lemmas 5 to 8 -/

lemma two_L_le_a (i : ℕ) : 2 * L d i ≤ a d i := by
  have := a_mul_eps (eps_pos hd) i
  nlinarith [a_pos hd i, eps_lt hd]

/-- rate comparison for the terminal values in (17) -/
lemma a_rate {i : ℕ} {p y : ℝ} (hy : 0 < y) (h : y ≤ p / (1 + eps d)) :
    4 * L d i ≤ a d i * (p / y - 1) := by
  have e := eps_pos hd
  have k : eps d ≤ p / y - 1 := by
    rw [le_div_iff₀ (by linarith)] at h
    have : 1 + eps d ≤ p / y := by rw [le_div_iff₀ hy]; linarith
    linarith
  rw [← a_mul_eps e]
  exact mul_le_mul_of_nonneg_left k (a_pos hd i).le

/-- rate comparison for the ratios in (17) -/
lemma b_rate {i : ℕ} {p S s : ℝ} (hp : 0 < p) (hs : 0 < s) (h : (1 + eta d i) * (S / p) ≤ s) :
    4 * L d i * p < b d i * (p - S / s) := by
  have e := eta_pos hd i
  have e1 := eta_lt hd i
  have b0 := b_pos hd i
  have k : S / s ≤ p / (1 + eta d i) := by
    rw [div_le_div_iff₀ hs (by linarith)]
    have := mul_le_mul_of_nonneg_right h hp.le
    have c : (1 + eta d i) * (S / p) * p = S * (1 + eta d i) := by field_simp
    linarith
  have k2 : p / (1 + eta d i) < p - p * eta d i / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    have := mul_pos (mul_pos hp e) (show 0 < 1 / 2 - eta d i / 2 by linarith)
    linarith
  have k3 := mul_lt_mul_of_pos_left (show p * eta d i / 2 < p - S / s by linarith) b0
  have := b_mul_eta (eps_pos hd) i
  have c : b d i * (p * eta d i / 2) = 4 * L d i * p := by
    calc _ = b d i * eta d i * p / 2 := by ring
      _ = _ := by rw [this]; ring
  linarith

lemma fresh_le {i : ℕ} (hi : 1 ≤ i) :
    a d i * (2 + A d i) ≤ eps d * d / (8 * (i : ℝ) ^ 2) := by
  have i1 : (0 : ℝ) < i := by exact_mod_cast hi
  have a1 : 1 ≤ A d i := by linarith [r_big hd hi, A_low hd i]
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  refine (price hd hi).trans (div_le_div₀ e.le ?_ (by positivity) ?_)
  · nlinarith [log2_high]
  · exact le_mul_of_one_le_right (by positivity) a1

/-- the saving behind (12) -/
lemma local_saving {i : ℕ} (hi : 1 ≤ i) :
    h d i * d ≤ eps d * d / (i : ℝ) ^ 2 - eps d * d / (4 * (i : ℝ) ^ 2) - a d i * (2 + A d i) := by
  have i1 : (0 : ℝ) < i := by exact_mod_cast hi
  have e : 0 < eps d * d / (i : ℝ) ^ 2 :=
    div_pos (mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)) (by positivity)
  have f := fresh_le hd hi
  have e1 : h d i * d = eps d * d / (i : ℝ) ^ 2 / 2 := by unfold h; field_simp
  have e2 : eps d * d / (4 * (i : ℝ) ^ 2) = eps d * d / (i : ℝ) ^ 2 / 4 := by field_simp
  have e3 : eps d * d / (8 * (i : ℝ) ^ 2) = eps d * d / (i : ℝ) ^ 2 / 8 := by field_simp
  rw [e3] at f
  rw [e1, e2]
  linarith

/-- the fresh cost behind (13) -/
lemma fresh_le_hs (m : ℕ) : a d (m + 1) * (2 + A d (m + 1)) ≤ hs d m * d := by
  refine (price hd (show 1 ≤ m + 1 by omega)).trans (le_of_eq ?_)
  unfold hs
  push_cast
  ring

/-- the saving behind (14) -/
lemma single_saving : eps d / 2 * d ≤ eps d * d - a d 1 * (2 + A d 1) := by
  have f := fresh_le hd (le_refl 1)
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  norm_num at f
  linarith

omit hd in
/-- `∑ 1/i² ≤ 2`, by telescoping -/
lemma sum_inv_sq (M : ℕ) : ∑ i ∈ Icc 1 M, 1 / (i : ℝ) ^ 2 ≤ 2 := by
  have k : ∀ n : ℕ, ∑ i ∈ Icc 1 (n + 1), 1 / (i : ℝ) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega)]
      have : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      push_cast
      linarith
  rcases M with _ | n
  · norm_num
  · have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [k n]

/-- the radical term of (22) is at most half of the left side above the threshold -/
lemma radical {i : ℕ} (hi : 1 ≤ i) {T : ℝ} (hT : Q d i ≤ T) :
    2 * √(2 * T / (eps d * d)) ≤ h d i * T / 2 := by
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  have h0 := h_pos hd hi
  have q0 : 0 < Q d i := div_pos (by norm_num) (by positivity)
  have T0 : 0 < T := q0.trans_le hT
  have k : √(2 * T / (eps d * d)) ≤ h d i * T / 4 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ e]
    unfold Q at hT
    rw [div_le_iff₀ (by positivity)] at hT
    have := mul_le_mul_of_nonneg_left hT (show 0 ≤ T / 16 by positivity)
    linarith
  linarith

/-- one interval of (23) -/
lemma interval {i : ℕ} (hi : 1 ≤ i) {T : ℕ → ℝ} (mono : Monotone T)
    (start : Q d i ≤ T (r d (i - 1)))
    (step : ∀ j, r d (i - 1) < j → j ≤ r d i →
      h d i * T j ≤ 2 * √(2 * T j / (eps d * d)) + T j - T (j - 1)) :
    T (r d (i - 1)) * G d i ≤ T (r d i) := by
  have h1 := h_le hd hi
  have h0 := h_pos hd hi
  have x0 : 0 ≤ 1 - h d i / 2 := by linarith
  have key : ∀ n, r d (i - 1) + n ≤ r d i →
      T (r d (i - 1)) ≤ T (r d (i - 1) + n) * (1 - h d i / 2) ^ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have s := step (r d (i - 1) + (n + 1)) (by omega) hn
      have q := radical hd hi (start.trans (mono (show r d (i - 1) ≤ r d (i - 1) + (n + 1) by omega)))
      rw [show r d (i - 1) + (n + 1) - 1 = r d (i - 1) + n by omega] at s
      have k : T (r d (i - 1) + n) ≤ T (r d (i - 1) + (n + 1)) * (1 - h d i / 2) := by linarith
      calc _ ≤ T (r d (i - 1) + n) * (1 - h d i / 2) ^ n := ih (by omega)
        _ ≤ T (r d (i - 1) + (n + 1)) * (1 - h d i / 2) * (1 - h d i / 2) ^ n :=
            mul_le_mul_of_nonneg_right k (pow_nonneg x0 n)
        _ = _ := by ring
  have db := r_double hd hi
  have f := key (r d i - r d (i - 1)) (by omega)
  rw [show r d (i - 1) + (r d i - r d (i - 1)) = r d i by omega] at f
  have e : 0 < eps d * d := mul_pos (eps_pos hd) (by exact_mod_cast d_pos hd)
  have T0 : 0 ≤ T (r d i) := by
    have q0 : 0 < Q d i := div_pos (by norm_num) (by positivity)
    exact (q0.trans_le start).le.trans (mono (by omega))
  have G0 := G_pos d i
  calc _ ≤ T (r d i) * (1 - h d i / 2) ^ (r d i - r d (i - 1)) * G d i :=
        mul_le_mul_of_nonneg_right f G0.le
    _ = T (r d i) * (G d i * (1 - h d i / 2) ^ (r d i - r d (i - 1))) := by ring
    _ ≤ T (r d i) * 1 := mul_le_mul_of_nonneg_left (shell_growth hd hi) T0
    _ = _ := mul_one _

/-- the whole radius iteration of Lemma 8: a mass function on radii obeying the seed (21) and
the shell bound (22) at every radius up to `r m` exceeds the cap (20) -/
theorem shells {m : ℕ} (hm : 1 ≤ m) {T : ℕ → ℝ} (mono : Monotone T)
    (seed : d * eps d ^ 3 / 8 ≤ T 1)
    (step : ∀ i, 1 ≤ i → i ≤ m → ∀ j, 1 < j → j ≤ r d i →
      h d i * T j ≤ 2 * √(2 * T j / (eps d * d)) + T j - T (j - 1)) :
    cap d m < T (r d m) := by
  have r1 : ∀ i, 1 ≤ r d i := by
    intro i
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exact le_rfl
    · have := r_big hd h
      have : (1 : ℝ) ≤ r d i := by linarith
      exact_mod_cast this
  have go : ∀ i, 1 ≤ i → i ≤ m → Q d i ≤ T (r d (i - 1)) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; exact (Q_one hd).trans seed
    | succ i hi ih =>
      intro hm'
      have q := ih (by omega)
      have := interval hd hi mono q fun j hj hj' =>
        step i hi (by omega) j (lt_of_le_of_lt (r1 _) hj) hj'
      calc _ ≤ Q d i * G d i := Q_succ hd hi
        _ ≤ T (r d (i - 1)) * G d i := mul_le_mul_of_nonneg_right q (G_pos d i).le
        _ ≤ T (r d i) := this
        _ = _ := by rw [show i + 1 - 1 = i by omega]
  have last := interval hd hm mono (go m hm le_rfl) fun j hj hj' =>
    step m hm le_rfl j (lt_of_le_of_lt (r1 _) hj) hj'
  have s := mul_le_mul_of_nonneg_right (seed.trans (mono (r1 (m - 1)))) (G_pos d m).le
  exact (cap_pos hd hm).trans_le (s.trans last)

end
end Par
end Half

