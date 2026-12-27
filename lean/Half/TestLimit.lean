import Half.Walk

/-! What tests of the kind used for the lower bound cannot prove: Proposition 16 of the paper. -/

namespace Half.Root.Walk
open Real
noncomputable section
variable {w : ℤ}

/-- A test on integer leads `x` and numbers `t` of free edges, for the target `w`. -/
structure IntTest (w : ℤ) (P : ℤ → ℕ → ℝ) : Prop where
  finish : ∀ x < w, P x 0 ≤ 0
  mean : ∀ x t, P (x+1) t + P (x-1) t = 2*(P x (t+1) + 1)
  shared : ∀ x < w, ∀ t, P x (t+2) - P x t < 2

/-- The test of the paper dominates every other test on the lattice points of one parity. -/
lemma compare {P : ℤ → ℕ → ℝ} (u : IntTest w P) {b : ℕ} (below : (b:ℤ) < w) (n r : ℕ)
    (par : n%2 = r%2) : P (b-r) n ≤ 4*U n r - n := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases n with
    | zero => simpa [U] using u.finish (b-r) (by omega)
    | succ n =>
      rcases r with _|r
      · have ne : 0 < n := by omega
        have prev := ih (n-1) (by omega) 0 (by omega)
        have k := u.shared b below (n-1)
        rw [show n-1+2 = n+1 by omega] at k
        rw [Nat.cast_zero,Nat.cast_zero,center] at prev
        rw [Nat.cast_zero,Nat.cast_zero,center]
        rw [sub_zero] at prev ⊢
        rw [Nat.cast_sub (by omega : 1 ≤ n)] at prev
        push_cast at prev ⊢
        linarith only [prev,k]
      have a := ih n (by omega) r (by omega)
      have c := ih n (by omega) (r+2) (by omega)
      have step := u.mean (b-((r+1:ℕ):ℤ)) n
      rw [show (b:ℤ)-((r+1:ℕ):ℤ)+1 = b-r by push_cast; ring,
        show (b:ℤ)-((r+1:ℕ):ℤ)-1 = b-((r+2:ℕ):ℤ) by push_cast; ring] at step
      rw [U.eq_2 _ n,show ((r+1:ℕ):ℝ)-1 = r by push_cast; ring,
        show ((r+1:ℕ):ℝ)+1 = ((r+2:ℕ):ℝ) by push_cast; ring, Nat.cast_succ n]
      linarith only [step,a,c]

lemma fourth (n : ℕ) (x b : ℝ) (h : 0 ≤ b) :
    16*b^2*(U n (b-x) + U n (b+x)) ≤
      x^4 + 6*n*x^2 + 3*(n:ℝ)^2 - 2*n := by
  induction n generalizing x with
  | zero =>
    have sq (y : ℝ) (hy : b ≤ y) : 16*b^2*(y-b)^2 ≤ y^4 := by
      have a : 4*b*(y-b) ≤ y^2 := by linarith only [sq_nonneg (y-2*b)]
      have z : 0 ≤ 4*b*(y-b) := mul_nonneg (by positivity) (sub_nonneg.mpr hy)
      linarith only [pow_le_pow_left₀ z a 2]
    simp only [U,Nat.cast_zero,neg_sub]
    rcases le_or_gt b x with a|a
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      linarith only [sq x a]
    rw [max_eq_right (by linarith)]
    rcases le_or_gt b (-x) with c|c
    · rw [max_eq_left (by linarith)]
      linarith only [sq (-x) c]
    rw [max_eq_right (by linarith)]
    linarith only [pow_nonneg (sq_nonneg x) 2]
  | succ n ih =>
    rw [U.eq_2 (b-x) n,U.eq_2 (b+x) n]
    push_cast
    rw [show b-x-1 = b-(x+1) by ring,show b-x+1 = b-(x-1) by ring,
      show b+x-1 = b+(x-1) by ring,show b+x+1 = b+(x+1) by ring]
    linarith only [ih (x+1),ih (x-1)]

/-- This bounds the method, not the value of the game. -/
theorem limit {d : ℕ} (hd : 0 < d) {P : ℤ → ℕ → ℝ} (u : IntTest w P) (start : 0 ≤ P 0 d) :
    (w:ℝ) ≤ √(3*d/8)+2 := by
  let a := √(3*d/8)
  let m := ⌈a⌉₊
  have h : a ≤ m := Nat.le_ceil a
  have lt : (m:ℝ) < a+1 := Nat.ceil_lt_add_one (by unfold a; positivity)
  have choice : ∃ b : ℕ, d%2 = b%2 ∧ a ≤ b ∧ (b:ℝ) < a+2 := by
    by_cases eq : d%2 = m%2
    · exact ⟨m,eq,h,by linarith⟩
    exact ⟨m+1,by omega,by push_cast; linarith,by push_cast; linarith⟩
  obtain ⟨b,par,lo,hi⟩ := choice
  by_contra! bad
  have less : (b:ℤ) < w := by exact_mod_cast hi.trans bad
  have k := compare u less d b par
  rw [sub_self] at k
  have p := start.trans k
  have sq := pow_le_pow_left₀ (show 0 ≤ a by unfold a; positivity) lo 2
  unfold a at sq
  rw [sq_sqrt (by positivity)] at sq
  have v := fourth d 0 b (by positivity)
  rw [sub_zero,add_zero] at v
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  linarith only [v,mul_nonneg (sq_nonneg (b:ℝ)) p,mul_le_mul_of_nonneg_right sq dp.le,dp]

end
end Half.Root.Walk
