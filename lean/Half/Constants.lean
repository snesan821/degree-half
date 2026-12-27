import Half.Graph

/-! The shorter bounds in Theorems 1 and 2 of the paper. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {d r : ℕ}
  {H : E → Finset V} {Y : Finset E}

lemma root_cap {a b c d L : ℝ} (l : 0 < L) (dp : 0 ≤ d) (cp : 0 ≤ c) (ac : a ≤ c)
    (ok : b ≤ (c-a)*c) :
    min d (a*√(d*L) + b*L) ≤ c*√(d*L) := by
  rcases le_or_gt d (c*√(d*L)) with h|h
  · exact (min_le_left ..).trans h
  have k : 0 < √(d*L) :=
    sqrt_pos_of_pos (mul_pos (lt_of_le_of_lt (mul_nonneg cp (sqrt_nonneg _)) h) l)
  have low : c*L ≤ √(d*L) := by
    apply le_of_mul_le_mul_right _ k
    rw [← pow_two,sq_sqrt (mul_nonneg dp l.le)]
    linarith only [mul_le_mul_of_nonneg_right h.le l.le]
  apply (min_le_right ..).trans
  linarith only [mul_le_mul_of_nonneg_right ok l.le,
    mul_le_mul_of_nonneg_left low (sub_nonneg.mpr ac)]

lemma remove_shift {d D c u a b : ℝ} (h : 2 ≤ d) (dd : d ≤ D)
    (lo : 15 ≤ c) (up : 0 ≤ u) (au : a ≤ u) (bu : b ≤ (u-a)*u)
    (slack : u^2 * (3601/3600) ≤ c^2) :
    min d (a*√(d*log (D+1))+b*log (D+1)) ≤ c*√(d*log D) := by
  have dp : 0 < d := by linarith
  have Dp : 0 < D := by linarith
  have lp : 1/2 ≤ log D := by
    linarith [log_two_gt_d9, log_le_log (by norm_num : (0:ℝ)<2) (h.trans dd)]
  have l : 0 < log D := by linarith
  have cp : 0 < c := by linarith
  have easy : d ≤ 225*log D → d ≤ c*√(d*log D) := by
    intro a
    apply (sq_le_sq₀ dp.le (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left a dp.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) lo 2) (mul_pos dp l).le]
  rcases le_or_gt D 64 with k|k
  · exact (min_le_left ..).trans (easy (by linarith))
  have four : 4 ≤ log D := by
    have r := log_at_least (n:=4) (x:=D) (by linarith)
    norm_num at r; exact r
  rcases le_or_gt D 600 with k|k
  · exact (min_le_left ..).trans (easy (by linarith))
  have six : 6 ≤ log D := by
    have r := log_at_least (n:=6) (x:=D) (by linarith)
    norm_num at r; exact r
  have sh : log (D+1) ≤ 3601/3600 * log D := by
    have x := log_le_sub_one_of_pos (div_pos (by linarith : 0<D+1) Dp)
    rw [log_div (by linarith : D+1 ≠ 0) Dp.ne'] at x
    have e : (D+1)/D ≤ 1+1/600 := (div_le_iff₀ Dp).mpr (by linarith)
    linarith
  have pl : 0 < log (D+1) := log_pos (by linarith)
  apply (root_cap pl dp.le up au bu).trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left sh (show 0 ≤ u^2*d by positivity),
    mul_le_mul_of_nonneg_right slack (mul_pos dp l).le]

lemma graph_unshifted (hd : 2 ≤ d) : graphWidth d ≤ 31/2*√((d:ℝ)*log d) :=
  remove_shift (Nat.cast_le.mpr hd) le_rfl (u:=3099/200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma rank_unshifted (hr : 2 ≤ r) (hd : 2 ≤ d) :
    width d ((r-1)*d+1) ≤ 156/5 * √((d:ℝ)*log (((r-1)*d:ℕ):ℝ)) := by
  unfold width
  rw [Nat.cast_add,Nat.cast_one]
  have le : d ≤ (r-1)*d := Nat.le_mul_of_pos_left d (by omega)
  exact remove_shift (by exact_mod_cast hd) (by exact_mod_cast le) (u:=6239/200)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end Half.Root
