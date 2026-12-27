import Half.Scales
namespace Half
open Finset Par Real
noncomputable section

def series (m : ℕ) := ∑ i ∈ Icc 1 m, 1 / (i : ℝ)^2
def factor (d m : ℕ) := eps d * d / (4 * ((m:ℝ)+1)^2 * A d (m+1))
def fee (d m n : ℕ) :=
  (if 2 ≤ n then eps d * d else 0) + eps d * d * series m + factor d m * log n

variable {d m k n l : ℕ}

lemma series_nn (m : ℕ) : 0 ≤ series m := sum_nonneg fun _ _ => by positivity

lemma log_nat_nn (n : ℕ) : 0 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp
  exact log_nonneg (by exact_mod_cast h)

variable (hd : 47 ≤ log d)
include hd

lemma factor_pos (m : ℕ) : 0 < factor d m := by
  have := eps_pos hd
  have := d_pos hd
  have := A_pos hd (show 1 ≤ m+1 by omega)
  unfold factor
  positivity

lemma fee_nn (m n : ℕ) : 0 ≤ fee d m n := by
  have := eps_pos hd
  have := series_nn m
  have := factor_pos hd m
  have := log_nat_nn n
  unfold fee
  split <;> positivity

lemma fee_mono (h : l ≤ n) : fee d m l ≤ fee d m n := by
  have ll : log l ≤ log n := by
    rcases Nat.eq_zero_or_pos l with rfl|hl
    · simpa using log_nat_nn n
    exact log_le_log (by exact_mod_cast hl) (by exact_mod_cast h)
  unfold fee
  apply add_le_add (add_le_add_left _ _) (mul_le_mul_of_nonneg_left ll (factor_pos hd m).le)
  have := eps_pos hd
  split_ifs <;> first | omega | exact le_rfl | positivity

lemma log_fee (size : n ≤ D d (m+1)) :
    factor d m * log n ≤ eps d * d / (4 * ((m:ℝ)+1)^2) := by
  have h : log n ≤ A d (m+1) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simpa using (A_pos hd (show 1 ≤ m+1 by omega)).le
    exact log_le_log (by exact_mod_cast hn) (by exact_mod_cast size :
      (n:ℝ) ≤ D d (m+1))
  apply (mul_le_mul_of_nonneg_left h (factor_pos hd m).le).trans_eq
  have := A_pos hd (show 1 ≤ m+1 by omega)
  unfold factor
  field_simp

lemma fee_upper (size : n ≤ D d (m+1)) : fee d m n ≤ 13/4 * (eps d * d) := by
  have he : 0 ≤ eps d * d := by have := eps_pos hd; positivity
  have h : eps d * d / (4*((m:ℝ)+1)^2) ≤ eps d * d / 4 :=
    div_le_div_of_nonneg_left he (by norm_num) (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  have h' := mul_le_mul_of_nonneg_left (sum_inv_sq m) he
  unfold fee series
  split <;> linarith [log_fee hd size]

lemma fee_local (le : k+1 ≤ m) (size : l ≤ D d (k+1)) (sub : l ≤ n) :
    h d (k+1)*d ≤ fee d m n - fee d k l - a d (k+1)*(2+A d (k+1)) := by
  have s : series k + 1 / ((k:ℝ)+1)^2 ≤ series m := by
    have q : series (k+1) ≤ series m :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right le) fun _ _ _ => by positivity
    unfold series at *
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one] at q
    exact q
  have nn := mul_nonneg (eps_pos hd).le (Nat.cast_nonneg (α:=ℝ) d)
  have h1 := mul_le_mul_of_nonneg_left s nn
  rw [mul_add,← mul_div_assoc,mul_one] at h1
  have h2 := local_saving hd (show 1 ≤ k+1 by omega)
  rw [Nat.cast_add,Nat.cast_one] at h2
  have h3 := mul_nonneg (factor_pos hd m).le (log_nat_nn n)
  unfold fee
  split_ifs <;> first | omega | linarith [log_fee hd size]

lemma fee_global (hl : 0 < l) (sub : 2*l ≤ n) :
    hs d m * d ≤ fee d m n - fee d m l - a d (m+1)*(2+A d (m+1)) := by
  have h := log_le_log (by positivity : 0 < 2*(l:ℝ)) (by exact_mod_cast sub : 2*(l:ℝ) ≤ n)
  rw [log_mul (by norm_num) (by positivity)] at h
  have h1 := mul_le_mul_of_nonneg_left h (factor_pos hd m).le
  rw [mul_add] at h1
  have eq : factor d m * log 2 = 2 * (hs d m * d) := by
    have := A_pos hd (show 1 ≤ m+1 by omega)
    unfold factor hs
    field_simp
    ring
  rw [eq] at h1
  have nn := mul_nonneg (eps_pos hd).le (Nat.cast_nonneg (α:=ℝ) d)
  unfold fee
  split_ifs <;> first | omega | linarith [fresh_le_hs hd m]

lemma fee_single (hn : 2 ≤ n) : eps d / 2 * d ≤
    fee d m n - fee d 0 1 - a d 1*(2+A d 1) := by
  have h : fee d 0 1 = 0 := by simp [fee,series]
  rw [h,fee,ite_eq_left hn]
  have nn := mul_nonneg (eps_pos hd).le (Nat.cast_nonneg (α:=ℝ) d)
  linarith [single_saving hd,mul_nonneg nn (series_nn m),mul_nonneg (factor_pos hd m).le (log_nat_nn n)]

end
end Half
