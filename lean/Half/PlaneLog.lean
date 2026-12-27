import Half.Plane

/-! On the affine plane of prime order `p ≥ 200000` Breaker cannot keep every lead at most
`√(p log p) / 4`. -/
namespace Half.Root.Plane
open Finset

theorem plane_log (p : ℕ) [hp : Fact p.Prime] (big : 200000 ≤ p) :
    ¬ Keeps (fun _ M B => ∀ v, (degree (through p) M v : ℝ) - degree (through p) B v ≤
      (⌊√(p * Real.log p) / 4⌋₊ : ℕ)) univ ∅ ∅ := by
  set L := Real.log p with hL
  have pR : (200000:ℝ) ≤ p := by exact_mod_cast big
  have p0 : (0:ℝ) < p := by linarith
  have L12 : (12:ℝ) ≤ L := by
    rw [hL,Real.le_log_iff_exp_le p0]
    have e1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have e : Real.exp 12 = (Real.exp 1)^12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have a : (Real.exp 1)^12 ≤ (2.7182818286:ℝ)^12 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 12
    have b : (2.7182818286:ℝ)^12 ≤ 200000 := by norm_num
    linarith
  have Lsmall : L ≤ p / 100 := by
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < p/200 by positivity)
    have b : Real.log (p/200) = L - Real.log 200 := by
      rw [Real.log_div p0.ne' (by norm_num)]
    have c : Real.log 200 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have e1 : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have e : Real.exp 6 = (Real.exp 1)^6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have a : (2.7182818283:ℝ)^6 ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) e1.le 6
      have b : (200:ℝ) ≤ (2.7182818283:ℝ)^6 := by norm_num
      linarith
    linarith
  have L0 : 0 < L := by linarith
  set ε := √(L / p) with hε
  have q0 : 0 < L / p := div_pos L0 p0
  have q1 : L / p < 1 := by rw [div_lt_one p0]; linarith
  have ε0 : 0 < ε := Real.sqrt_pos.mpr q0
  have ε1 : ε < 1 := by
    have h := Real.sqrt_lt_sqrt q0.le q1
    rwa [Real.sqrt_one] at h
  have εsq : ε^2 = L / p := Real.sq_sqrt q0.le
  set k := ⌊√(p * L) / 4⌋₊ with hk
  have kle : (k:ℝ) ≤ √(p * L) / 4 := Nat.floor_le (by positivity)
  have prod : ε * √(p * L) = L := by
    rw [hε,← Real.sqrt_mul q0.le]
    have e : L / p * (p * L) = L^2 := by field_simp
    rw [e,Real.sqrt_sq L0.le]
  have εk : k * ε ≤ L / 4 := by
    have h := mul_le_mul_of_nonneg_left kle ε0.le
    have e : ε * (√(p * L) / 4) = L/4 := by linear_combination prod / 4
    linarith
  have root : √(p * L) ≤ p / 10 := by
    rw [show (p:ℝ)/10 = √((p/10)^2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have k40 : (k:ℝ) ≤ p / 40 := by linarith
  have nlow : (0.45:ℝ) * p ≤ ((p - k)/2 : ℕ) := by
    have h2 : p ≤ 2 * ((p - k)/2) + k + 1 := by omega
    have h3 : (p:ℝ) ≤ 2 * (((p - k)/2 : ℕ) : ℝ) + k + 1 := by exact_mod_cast h2
    linarith
  apply plane_no_keep p k ε ε0 ε1
  have t1 : (1+ε)^k ≤ Real.exp (L/4) := by
    have a : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
    calc (1+ε)^k ≤ (Real.exp ε)^k := pow_le_pow_left₀ (by linarith) a k
      _ = Real.exp (k * ε) := (Real.exp_nat_mul ε k).symm
      _ ≤ Real.exp (L/4) := Real.exp_le_exp.mpr εk
  have t2 : ε^2 * p / (2*(p+1)) ≤ L / (2*p) := by
    rw [εsq,div_mul_cancel₀ L p0.ne',div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have sq1 : 0 ≤ 1 - ε^2 := by rw [εsq]; linarith
  have t3 : (1-ε^2)^((p-k)/2) ≤ Real.exp (-(0.45*L)) := by
    have a : 1 - ε^2 ≤ Real.exp (-ε^2) := by linarith [Real.add_one_le_exp (-ε^2)]
    calc (1-ε^2)^((p-k)/2) ≤ (Real.exp (-ε^2))^((p-k)/2) := pow_le_pow_left₀ sq1 a _
      _ = Real.exp (((p-k)/2 : ℕ) * (-ε^2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(0.45*L)) := Real.exp_le_exp.mpr (by
          rw [εsq]
          have h := mul_le_mul_of_nonneg_right nlow q0.le
          have e : 0.45 * (p:ℝ) * (L/p) = 0.45 * L := by field_simp
          linarith)
  have expL : Real.exp L = p := Real.exp_log p0
  have A : Real.exp (L/4) * (L/(2*p)) ≤ 2/3 := by
    have e : Real.exp (L/4) * Real.exp (3*L/4) = p := by
      rw [← Real.exp_add,← expL]; ring_nf
    have b : 1 + 3*L/4 ≤ Real.exp (3*L/4) := by linarith [Real.add_one_le_exp (3*L/4)]
    have x0 : 0 < Real.exp (L/4) := Real.exp_pos _
    have y0 : 0 < Real.exp (3*L/4) := Real.exp_pos _
    have r : Real.exp (L/4) * (L/(2*p)) = L / (2 * Real.exp (3*L/4)) := by
      rw [← e]; field_simp
    rw [r,div_le_iff₀ (by positivity)]
    linarith
  have Bd : Real.exp (L/4) * Real.exp (-(0.45*L)) ≤ 5/17 := by
    rw [← Real.exp_add]
    have e : L/4 + -(0.45*L) = -(0.2*L) := by ring
    rw [e,Real.exp_neg]
    have b : 1 + 0.2*L ≤ Real.exp (0.2*L) := by linarith [Real.add_one_le_exp (0.2*L)]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have i : ((5:ℝ)/17)⁻¹ = 17/5 := by norm_num
    rw [i]
    linarith
  calc (1+ε)^k * (ε^2 * p / (2*(p+1)) + (1-ε^2)^((p-k)/2))
      ≤ Real.exp (L/4) * (L/(2*p) + Real.exp (-(0.45*L))) :=
        mul_le_mul t1 (add_le_add t2 t3) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (L/4) * (L/(2*p)) + Real.exp (L/4) * Real.exp (-(0.45*L)) := by ring
    _ ≤ 2/3 + 5/17 := add_le_add A Bd
    _ < 1 := by norm_num

end Half.Root.Plane
