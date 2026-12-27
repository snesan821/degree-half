import Half.Mass

/-! Second differences of `U` and its convexity in the number of steps. -/

namespace Half.Root.Walk
noncomputable section

def bend (n : ℕ) (k : ℤ) := U n (k-1) - 2*U n k + U n (k+1)

lemma bend_zero (n : ℕ) : bend n 0 = 1 := by
  simp only [bend,Int.cast_zero,zero_sub,zero_add,center]
  linarith [symm n 1]

lemma change (n : ℕ) (k : ℤ) :
    bend (n+1) k = (bend n (k-1) + bend n (k+1))/2 := by
  unfold bend
  push_cast
  simp only [U.eq_2]
  ring_nf

lemma third (n : ℕ) (k : ℤ) :
    bend n k - bend n (k+1) = mass n k + mass n (k+1) := by
  induction n generalizing k with
  | zero =>
    rcases lt_trichotomy k 0 with h|rfl|h
    · by_cases l : k = -1
      · subst k; norm_num [bend,U,mass]
      have a : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      simp only [bend,U,mass,Int.cast_add,Int.cast_one,ite_eq_right (ne_of_lt h),
        ite_eq_right (show k+1 ≠ 0 by omega)]
      repeat rw [max_eq_left (by linarith)]
      ring
    · norm_num [bend,U,mass]
    have a : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    simp only [bend,U,mass,Int.cast_add,Int.cast_one,ite_eq_right (ne_of_gt h),
      ite_eq_right (show k+1 ≠ 0 by omega)]
    repeat rw [max_eq_right (by linarith)]
    norm_num
  | succ n ih =>
    rw [change,change,mass.eq_2 k n,mass.eq_2 (k+1) n]
    have h := ih (k-1)
    rw [show k-1+1 = k+1-1 by omega] at h
    linarith only [h,ih (k+1)]

lemma curvature (n k : ℕ) : 1 - k*peak n ≤ bend n k := by
  induction k with
  | zero => simp [bend_zero]
  | succ k ih =>
    have m := adjacent n k
    rw [← neighbor n,← show p n = mass n 0 from rfl] at m
    change _ ≤ peak n at m
    push_cast
    linarith only [ih,m,third n k]

def first (n : ℕ) := U n 0 - U n 1 + 1/2

lemma step (n : ℕ) : first (n+1) = first n + peak n/2 := by
  have a := third n 0
  rw [bend_zero,zero_add,← neighbor n] at a
  unfold bend at a
  norm_num only [Int.cast_one,sub_self] at a
  unfold first peak p
  rw [center,center,U.eq_2 1 n,sub_self]
  push_cast
  unfold p at a
  linarith only [a,center n]

lemma initial (n : ℕ) : first n = (n+1/2:ℝ)*p n + (n+1:ℝ)*p (n+1) := by
  induction n with
  | zero => norm_num [first,U,p,mass]
  | succ n ih =>
    rw [step,ih,peak]
    push_cast
    linarith only [ratio n]

lemma convex (b : ℕ) : Monotone (fun n => U (n+1) b - U n b) := by
  have h (n : ℕ) : U (n+1) b - U n b = bend n b / 2 := by
    rw [U.eq_2 b n, bend, Int.cast_natCast]
    ring
  apply monotone_nat_of_le_succ
  intro n
  rw [h,h]
  cases b with
  | zero => simp [bend_zero]
  | succ b =>
    push_cast
    rw [change,add_sub_cancel_right]
    have k := third n ((b:ℤ)+1)
    rw [show (b:ℤ)+1+1 = b+2 by omega] at k ⊢
    linarith only [k,third n b,mode n b (by omega)]

lemma supporting (b d : ℕ) :
    ∃ s : ℝ, ∀ n : ℕ, U d b + s*(n-d) ≤ U n b := by
  refine ⟨U (d+1) b - U d b,fun n => ?_⟩
  rcases le_total d n with a|a
  · induction n, a using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      push_cast
      have k : U (d+1) b - U d b ≤ U (n+1) b - U n b := convex b hn
      linarith only [k,ih]
  induction a using Nat.decreasingInduction with
  | self => simp
  | of_succ n hn ih =>
    push_cast at ih
    have k : U (n+1) b - U n b ≤ U (d+1) b - U d b := convex b (by omega : n ≤ d)
    linarith only [k,ih]

lemma lower (n k : ℕ) :
    (n:ℝ)/2 + (k:ℝ)^2/2 - k*first n - ((k:ℝ)^3-k)/6*peak n ≤ U n k := by
  have slope (b : ℕ) : (b:ℝ)+1/2-first n - b*(b+1:ℝ)/2*peak n ≤
      U n (b+1) - U n b := by
    induction b with
    | zero => simp [first]
    | succ b ih =>
      have h := curvature n (b+1)
      unfold bend at h
      push_cast at h ⊢
      rw [add_sub_cancel_right] at h
      linarith only [h,ih]
  induction k with
  | zero => simp [center]
  | succ k ih =>
    push_cast
    linarith only [ih,slope k]

end
end Half.Root.Walk
