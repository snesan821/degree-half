import Half.CoverExists

/-! The hypothesis of `cover_exists` follows from `d 2^d ≤ n · ballSize d R`. -/
namespace Half.Root
open Finset

theorem cover_hyp {d R n : ℕ} (hd : 1 ≤ d) (h : d * 2^d ≤ n * ballSize d R) :
    2^d * (2^d - ballSize d R)^n < (2^d)^n := by
  have vle := ballSize_le d R
  generalize ballSize d R = v at h vle
  have t0 : (0:ℝ) < 2^d := by positivity
  have vle' : (v:ℝ) ≤ 2^d := by exact_mod_cast vle
  have h' : (d:ℝ) * 2^d ≤ n * v := by exact_mod_cast h
  have q : (2:ℝ)^d - v ≤ 2^d * Real.exp (-((v:ℝ)/2^d)) := by
    have a := Real.add_one_le_exp (-((v:ℝ)/2^d))
    have b : 1 - (v:ℝ)/2^d ≤ Real.exp (-((v:ℝ)/2^d)) := by linarith
    have c : (2:ℝ)^d - v = 2^d * (1 - (v:ℝ)/2^d) := by field_simp
    rw [c]
    exact mul_le_mul_of_nonneg_left b t0.le
  have nonneg : (0:ℝ) ≤ 2^d - v := sub_nonneg.mpr vle'
  have step : ((2:ℝ)^d - v)^n ≤ ((2:ℝ)^d)^n * Real.exp (-(d:ℝ)) := by
    have p := pow_le_pow_left₀ nonneg q n
    rw [mul_pow,← Real.exp_nat_mul] at p
    refine p.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have : (d:ℝ) ≤ n * v / 2^d := (le_div_iff₀ t0).mpr h'
    have e : (n:ℝ) * -((v:ℝ)/2^d) = -(n * v / 2^d) := by ring
    rw [e]
    linarith
  have e2 : Real.exp (-(d:ℝ)) * 2^d < 1 := by
    have two : (2:ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
      linarith
    have pw : (2:ℝ)^d < (Real.exp 1)^d := pow_lt_pow_left₀ two (by norm_num) (by omega)
    rw [← Real.exp_nat_mul,mul_one] at pw
    rw [Real.exp_neg]
    have pos := Real.exp_pos (d:ℝ)
    rw [inv_mul_lt_iff₀ pos]
    linarith
  have real : (2:ℝ)^d * ((2:ℝ)^d - v)^n < ((2:ℝ)^d)^n := by
    have pn : (0:ℝ) < ((2:ℝ)^d)^n := by positivity
    calc (2:ℝ)^d * ((2:ℝ)^d - v)^n ≤ 2^d * (((2:ℝ)^d)^n * Real.exp (-(d:ℝ))) :=
          mul_le_mul_of_nonneg_left step t0.le
      _ = ((2:ℝ)^d)^n * (Real.exp (-(d:ℝ)) * 2^d) := by ring
      _ < ((2:ℝ)^d)^n * 1 := mul_lt_mul_of_pos_left e2 pn
      _ = ((2:ℝ)^d)^n := mul_one _
  have cast : ((2^d * (2^d - v)^n : ℕ) : ℝ) < (((2^d)^n : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub vle]
    exact real
  exact_mod_cast cast

end Half.Root
