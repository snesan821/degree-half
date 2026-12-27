import Half.Expo

/-! The explicit form of Beck's bound: with at most one common vertex of two labels, at least
`r ≥ 200000` vertices in a label and `log r ≤ d / 100`, Breaker cannot keep every lead at most
`√(d log r) / 4`. -/
namespace Half.Root.Expo
open Finset

/-- The inequality of `no_keep` for `ε = √(log r / d)` and `k = ⌊√(d log r) / 4⌋`. -/
theorem key_log (d r : ℕ) (big : 200000 ≤ r) (small : Real.log r ≤ (d:ℝ) / 100) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (1+ε)^(⌊√(d * Real.log r) / 4⌋₊) * (ε^2 * ((1:ℕ):ℝ) * d / (2*r) +
        (1-ε^2)^((d - ⌊√(d * Real.log r) / 4⌋₊)/2)) < 1 := by
  set L := Real.log r with hL
  have rR : (200000:ℝ) ≤ r := by exact_mod_cast big
  have r0 : (0:ℝ) < r := by linarith
  have L12 : (12:ℝ) ≤ L := by
    rw [hL,Real.le_log_iff_exp_le r0]
    have e1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have e : Real.exp 12 = (Real.exp 1)^12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have a : (Real.exp 1)^12 ≤ (2.7182818286:ℝ)^12 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 12
    have b : (2.7182818286:ℝ)^12 ≤ 200000 := by norm_num
    linarith
  have L0 : 0 < L := by linarith
  have d1200 : (1200:ℝ) ≤ d := by linarith
  have d0 : (0:ℝ) < d := by linarith
  set ε := √(L / d) with hε
  have q0 : 0 < L / d := div_pos L0 d0
  have q1 : L / d < 1 := by rw [div_lt_one d0]; linarith
  have ε0 : 0 < ε := Real.sqrt_pos.mpr q0
  have ε1 : ε < 1 := by
    have h := Real.sqrt_lt_sqrt q0.le q1
    rwa [Real.sqrt_one] at h
  have εsq : ε^2 = L / d := Real.sq_sqrt q0.le
  set k := ⌊√(d * L) / 4⌋₊ with hk
  have kle : (k:ℝ) ≤ √(d * L) / 4 := Nat.floor_le (by positivity)
  have prod : ε * √(d * L) = L := by
    rw [hε,← Real.sqrt_mul q0.le]
    have e : L / d * (d * L) = L^2 := by field_simp
    rw [e,Real.sqrt_sq L0.le]
  have εk : k * ε ≤ L / 4 := by
    have h := mul_le_mul_of_nonneg_left kle ε0.le
    have e : ε * (√(d * L) / 4) = L/4 := by linear_combination prod / 4
    linarith
  have root : √(d * L) ≤ d / 10 := by
    rw [show (d:ℝ)/10 = √((d/10)^2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have k40 : (k:ℝ) ≤ d / 40 := by linarith
  have nlow : (0.45:ℝ) * d ≤ ((d - k)/2 : ℕ) := by
    have h2 : d ≤ 2 * ((d - k)/2) + k + 1 := by omega
    have h3 : (d:ℝ) ≤ 2 * (((d - k)/2 : ℕ) : ℝ) + k + 1 := by exact_mod_cast h2
    linarith
  refine ⟨ε,ε0,ε1,?_⟩
  have t1 : (1+ε)^k ≤ Real.exp (L/4) := by
    have a : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
    calc (1+ε)^k ≤ (Real.exp ε)^k := pow_le_pow_left₀ (by linarith) a k
      _ = Real.exp (k * ε) := (Real.exp_nat_mul ε k).symm
      _ ≤ Real.exp (L/4) := Real.exp_le_exp.mpr εk
  have t2 : ε^2 * ((1:ℕ):ℝ) * d / (2*r) = L / (2*r) := by
    rw [εsq]
    push_cast
    field_simp
  have sq1 : 0 ≤ 1 - ε^2 := by rw [εsq]; linarith
  have t3 : (1-ε^2)^((d-k)/2) ≤ Real.exp (-(0.45*L)) := by
    have a : 1 - ε^2 ≤ Real.exp (-ε^2) := by linarith [Real.add_one_le_exp (-ε^2)]
    calc (1-ε^2)^((d-k)/2) ≤ (Real.exp (-ε^2))^((d-k)/2) := pow_le_pow_left₀ sq1 a _
      _ = Real.exp (((d-k)/2 : ℕ) * (-ε^2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(0.45*L)) := Real.exp_le_exp.mpr (by
          rw [εsq]
          have h := mul_le_mul_of_nonneg_right nlow q0.le
          have e : 0.45 * (d:ℝ) * (L/d) = 0.45 * L := by field_simp
          linarith)
  have expL : Real.exp L = r := Real.exp_log r0
  have A : Real.exp (L/4) * (L/(2*r)) ≤ 2/3 := by
    have e : Real.exp (L/4) * Real.exp (3*L/4) = r := by
      rw [← Real.exp_add,← expL]; ring_nf
    have b : 1 + 3*L/4 ≤ Real.exp (3*L/4) := by linarith [Real.add_one_le_exp (3*L/4)]
    have x0 : 0 < Real.exp (L/4) := Real.exp_pos _
    have y0 : 0 < Real.exp (3*L/4) := Real.exp_pos _
    have rr : Real.exp (L/4) * (L/(2*r)) = L / (2 * Real.exp (3*L/4)) := by
      rw [← e]; field_simp
    rw [rr,div_le_iff₀ (by positivity)]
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
  rw [t2]
  calc (1+ε)^k * (L/(2*r) + (1-ε^2)^((d-k)/2))
      ≤ Real.exp (L/4) * (L/(2*r) + Real.exp (-(0.45*L))) :=
        mul_le_mul t1 (add_le_add le_rfl t3) (by positivity) (Real.exp_pos _).le
    _ = Real.exp (L/4) * (L/(2*r)) + Real.exp (L/4) * Real.exp (-(0.45*L)) := by ring
    _ ≤ 2/3 + 5/17 := add_le_add A Bd
    _ < 1 := by norm_num

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Beck's bound in explicit form. -/
theorem no_keep_log (d r : ℕ) (big : 200000 ≤ r) (small : Real.log r ≤ (d:ℝ) / 100)
    [Nonempty V] (H : E → Finset V) (X : Finset E) (deg : ∀ v, degree H X v = d)
    (rank : ∀ e ∈ X, r ≤ (H e).card)
    (pair : ∀ e ∈ X, ∀ f ∈ X, e ≠ f → (H e ∩ H f).card ≤ 1) :
    ¬ Keeps (fun _ M B => ∀ v, (degree H M v : ℝ) - degree H B v ≤
      (⌊√(d * Real.log r) / 4⌋₊ : ℕ)) X ∅ ∅ := by
  obtain ⟨ε,h0,h1,key⟩ := key_log d r big small
  exact no_keep d r 1 _ ε h0 h1 H X deg rank pair (by omega) key

end Half.Root.Expo
