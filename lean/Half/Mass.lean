import Half.Walk

/-! Probabilities of the random walk. -/

namespace Half.Root.Walk
noncomputable section

def mass : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => (mass n (k-1)+mass n (k+1))/2

lemma reflect (n : ℕ) (k : ℤ) : mass n (-k) = mass n k := by
  induction n generalizing k with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,mass,show -k-1 = -(k+1) by omega,show -k+1 = -(k-1) by omega,ih,ih,add_comm]

lemma mode (n : ℕ) (k : ℤ) (h : 0 ≤ k) : mass n (k+2) ≤ mass n k := by
  induction n generalizing k with
  | zero => simp [mass,show k+2 ≠ 0 by omega]; split <;> norm_num
  | succ n ih =>
    rw [mass,mass]
    have a : mass n (k+2-1) ≤ mass n (k-1) := by
      rcases eq_or_lt_of_le h with rfl|r
      · simpa using (reflect n 1).ge
      rw [show k+2-1 = k-1+2 by omega]
      exact ih _ (by omega)
    rw [show k+2+1 = k+1+2 by omega]
    exact div_le_div_of_nonneg_right (add_le_add a (ih _ (by omega))) (by norm_num)

lemma adjacent (n k : ℕ) : mass n k + mass n (k+1) ≤ mass n 0 + mass n 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [show (k:ℤ)+1+1 = k+2 by omega]
    linarith only [ih,mode n k (by omega)]

lemma balance (n : ℕ) (j : ℤ) :
    (j:ℝ)*mass (n+1) j = (n+1:ℝ)/2*(mass n (j-1)-mass n (j+1)) := by
  induction n generalizing j with
  | zero =>
    simp only [mass,Nat.cast_zero]
    by_cases h : j = 1
    · subst j; norm_num
    by_cases k : j = -1
    · subst j; norm_num
    simp [show j-1 ≠ 0 by omega,show j+1 ≠ 0 by omega]
  | succ n ih =>
    have a := ih (j-1)
    have b := ih (j+1)
    push_cast at a b ⊢
    rw [mass.eq_2 j (n+1)]
    have u := mass.eq_2 (j-1) n
    have v := mass.eq_2 (j+1) n
    rw [show j-1+1 = j by omega] at a u
    rw [show j+1-1 = j by omega] at b v
    linarith only [a,b,congrArg (fun x => ((n:ℝ)+1)*x) u,congrArg (fun x => ((n:ℝ)+1)*x) v]

def p (n : ℕ) := mass n 0
def peak (n : ℕ) := p n + p (n+1)

lemma neighbor (n : ℕ) : p (n+1) = mass n 1 := by
  unfold p
  rw [mass,zero_sub,reflect,zero_add]
  ring

lemma ratio (n : ℕ) : (n+2:ℝ)*p (n+2) = (n+1:ℝ)*p n := by
  have h := balance n 1
  norm_num at h
  rw [neighbor]
  unfold p
  have a := mass.eq_2 1 n
  norm_num at a
  linarith [congrArg (fun y => (n:ℝ)*y) a]

lemma alternate (n : ℕ) : p n = 0 ∨ p (n+1) = 0 := by
  induction n with
  | zero => right; norm_num [p,mass]
  | succ n ih =>
    rcases ih with h|h
    · right
      have k := ratio n
      rw [h,mul_zero] at k
      exact (mul_eq_zero.mp k).resolve_left (by positivity)
    exact .inl h

lemma center_bound (n : ℕ) (h : 4 ≤ n) :
    ((n:ℝ)+11/20)*(p n)^2 ≤ 16/25 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · omega
    · omega
    by_cases a : 4 ≤ n
    · have prev := ih n (by omega) a
      have lo : (4:ℝ) ≤ n := by exact_mod_cast a
      have div : p (n+2) = (n+1:ℝ)*p n / (n+2:ℝ) :=
        (eq_div_iff (by positivity)).mpr ((mul_comm ..).trans (ratio n))
      rw [div]
      push_cast
      field_simp
      linarith only [mul_le_mul_of_nonneg_right prev (sq_nonneg (n+2:ℝ)),
        mul_le_mul_of_nonneg_right lo (sq_nonneg (p n)),sq_nonneg (p n)]
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl <;> norm_num [p,mass]

end
end Half.Root.Walk
