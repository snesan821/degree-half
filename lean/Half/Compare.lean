import Half.Prediction

/-! The two-sided comparison of averages along a chain, for Lemma 12 of the paper. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i : ℕ} {u : Scale}
  {X : Dep V} {p q x : V → ℝ} {C S B : Finset V} {A : ℕ → Finset V} {z : Labels V}

/-- Clip before paying the quadratic error, even for an unbounded q/p. -/
lemma clip_abs {a b l : ℝ} (lo : 0 ≤ l) (hi : l ≤ 1) (d : 0 < |min 1 a - min 1 b|) :
    |min 1 a - min 1 b| - l ≤ |a-b| - l*a := by
  rcases le_total a b with h|h
  · have k : a ≤ 1 := by
      by_contra! k
      rw [min_eq_left k.le,min_eq_left (k.le.trans h),sub_self,abs_zero] at d
      exact lt_irrefl _ d
    rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_left 1 h)),abs_of_nonpos (sub_nonpos.mpr h),
      min_eq_right k]
    linarith [min_le_right 1 b,mul_le_mul_of_nonneg_left k lo]
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left 1 h)),abs_of_nonneg (sub_nonneg.mpr h)]
  have k : b ≤ 1 := by
    by_contra! k
    rw [min_eq_left k.le,min_eq_left (k.le.trans h),sub_self,abs_zero] at d
    exact lt_irrefl _ d
  rw [min_eq_right k]
  rcases le_total a 1 with r|r
  · rw [min_eq_right r]; linarith [mul_le_mul_of_nonneg_left r lo]
  rw [min_eq_left r]
  nlinarith

lemma both {P Q R T E : ℝ} (p : 0 < P)
    (up : u.α i * ((41/100*u.t i) * (Q-P/R*T) - 3/5*(41/100*u.t i)^2 * Q) ≤ E)
    (dn : u.α i * (-(41/100*u.t i) * (Q-P/R*T) - 3/5*(-(41/100*u.t i))^2 * Q) ≤ E)
    (d : 0 < |min 1 (Q/P) - min 1 (T/R)|) :
    u.α i*u.t i * (P * (|min 1 (Q/P) - min 1 (T/R)| - 123/500*u.t i)) ≤ 100/41*E := by
  have l := clip_abs (l:=123/500*u.t i) (by linarith [u.tp i]) (by linarith [u.ts i]) d
  have k := mul_le_mul_of_nonneg_left l p.le
  have eq : P * (|Q/P - T/R| - 123/500*u.t i*(Q/P)) =
      |Q - P/R*T| - 123/500*u.t i*Q := by
    rw [mul_sub,← abs_of_pos p,← abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne',
      mul_left_comm P, mul_div_cancel₀ _ p.ne',show P*(T/R) = P/R*T by ring]
  rw [eq] at k
  have v := mul_le_mul_of_nonneg_left k (mul_pos (u.ap i) (u.tp i)).le
  rcases le_total (P/R*T) Q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at v; linarith only [v,up]
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at v; linarith only [v,dn]

lemma compare_step (h : u.Fit X univ x z) (hq : Pos q) (hx : Pos x)
    (cl : (graph u X i).Clique B) (ne : S.Nonempty) (s : S ⊆ B) {b : ℝ} (bp : 0 ≤ b)
    (big : M i * b ≤ ∑ j ∈ S, x j) :
    b * |ratio q x S - ratio q x B| ≤ 123/500*u.t i*b + 100/41*u.regret X univ q z i := by
  have tn := u.tp i
  have up := u.ts i
  have bn := ne.mono s
  apply pay_step (u:=u) bp (by positivity) (mul_nonneg (by norm_num) (h.nn hq _)) big
  apply both (hx.total ne)
  · exact h.tilt hq hx cl bn s (subset_univ _) (by norm_num) (by linarith)
      (by rw [min_eq_left (by positivity)]; norm_num)
  exact h.tilt hq hx cl bn s (subset_univ _) (by norm_num) (by linarith)
    (by rw [min_eq_right (by linarith)]; linarith)

lemma Chain.compare (a : u.Chain X p C m S A) (h : u.Fit X univ x z) (hq : Pos q)
    (hx : Pos x) (le : ∀ i, p i ≤ x i) {b : ℝ} (bp : 0 ≤ b) (b1 : b ≤ 1)
    (bs : b ≤ ∑ j ∈ S, p j) :
    b * |ratio q x S - ratio q x C| ≤
      41/125*u.η + 100/41*(u.billZ univ q z - u.Pool X univ q) := by
  let y := fun i => if i ≤ m then |ratio q x (A i) - ratio q x C| else 0
  have step (i) (hi : i ≤ m) : b*(y i - y (i+1)) ≤
      123/500*u.t i*b + 100/41*u.regret X univ q z i := by
    have big : M i*b ≤ ∑ j ∈ A i, x j :=
      ((mul_le_mul_of_nonneg_left bs (by unfold M; positivity : 0 ≤ M i)).trans
        (a.grow i hi)).trans (sum_le_sum fun j _ => le j)
    simp only [y,ite_eq_left hi]
    rcases hi.eq_or_lt with rfl|lt
    · rw [ite_eq_right (Nat.not_succ_le_self i),sub_zero]
      exact compare_step h hq hx a.last (a.ne _ le_rfl) (a.sub _ le_rfl) bp big
    rw [ite_eq_left (show i+1 ≤ m from lt)]
    apply le_trans _ (compare_step h hq hx (a.step _ lt).2 (a.ne _ hi) (a.step _ lt).1 bp big)
    exact mul_le_mul_of_nonneg_left (by linarith only [abs_sub_le (ratio q x (A i)) (ratio q x (A (i+1))) (ratio q x C)]) bp
  have l := telescope m (by norm_num : (0:ℝ) ≤ 123/500) bp step
  simp only [y,Nat.zero_le,Nat.not_succ_le_self,ite_true,ite_false,a.first,sub_zero,← mul_sum] at l
  have sum := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ a.size))
    (f:=u.regret X univ q z) (fun j _ _ => h.nn hq j)
  rw [total_regret] at sum
  linarith only [l,sum,mul_le_mul_of_nonneg_left b1 u.pos.le]

end
end Half.Root.Scale
