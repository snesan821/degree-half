import Half.Chains

/-! Lemma 11 of the paper: what the deletion of a label releases. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {m : ℕ} {u : Scale} {H : E → Finset V}
  {X : Dep V} {F : Finset E} {p x : V → ℝ} {C S : Finset V} {e : E}
  {A : ℕ → Finset V} {z : Labels V}

lemma clipped {P Q R T : ℝ} (p : 0 < P) (q : 0 < Q) (r : 0 < R) (t : 0 < T)
    (d : 0 < min 1 (T/R) - min 1 (Q/P)) :
    P*(min 1 (T/R) - min 1 (Q/P)) ≤ P - Q/T*R := by
  have h : Q/P < 1 := by
    by_contra! h
    rw [min_eq_left h] at d
    linarith [min_le_left (1:ℝ) (T/R)]
  rw [min_eq_right h.le] at d ⊢
  have id := mul_div_cancel₀ Q p.ne'
  rcases le_total R T with k|k
  · rw [min_eq_left ((one_le_div r).mpr k),mul_sub,id]
    linarith [mul_le_mul_of_nonneg_left k (div_pos q t).le,div_mul_cancel₀ Q t.ne']
  rw [min_eq_right ((div_le_one r).mpr k)] at d ⊢
  have y := mul_le_mul_of_nonneg_right (show P ≤ P*R/T by rw [le_div_iff₀ t]; gcongr) d.le
  apply y.trans_eq
  field_simp

lemma Chain.predict (a : u.Chain X p C m S A) (h : u.Fit X C x z) (hp : Pos p) (hx : Pos x) :
    (1-2/3*u.η)*(∑ j ∈ S, p j) ≤ (∑ j ∈ S, x j) +
      (u.billZ C p z - u.Pool X C p) + u.α m * (term C p x - term C p p) := by
  let T := u.α m * (term C p x - term C p p)
  let R := fun i => u.regret X C p z i + if i = m then T else 0
  let y := fun i => if i ≤ m then -ratio x p (A i) else -1
  have tn : 0 ≤ T := mul_nonneg (u.ap _).le (sub_nonneg.mpr (term_min C hp hx))
  have ne : S.Nonempty := a.first ▸ a.ne 0 (Nat.zero_le m)
  have bp := hp.total ne
  have step (i) (hi : i ≤ m) :
      (∑ j ∈ S, p j)*(y i - y (i+1)) ≤ 1/2*u.t i*(∑ j ∈ S, p j) + R i := by
    have nn : 0 ≤ u.regret X C p z i := h.nn hp _
    apply pay_step (u:=u) bp.le (by have := u.tp i; positivity)
      (add_nonneg nn (by split; exact tn; exact le_rfl)) (a.grow _ hi)
    intro d
    simp only [y,ite_eq_left hi] at d ⊢
    rcases hi.eq_or_lt with rfl|lt
    · simp only [Nat.not_succ_le_self,ite_false,ite_true,neg_sub_neg] at d ⊢
      have k := mul_le_mul_of_nonneg_left (term_est (a.sub _ le_rfl) hp hx (u.tp i).le) (u.ap i).le
      have l : (∑ j ∈ A i, p j)*(1-ratio x p (A i)) ≤
          (∑ j ∈ A i, p j) - ∑ j ∈ A i, x j := by
        have ap := hp.total (a.ne i le_rfl)
        unfold ratio at d ⊢
        rw [min_eq_right (by
          by_contra! bad
          rw [min_eq_left bad.le] at d
          linarith),mul_sub,mul_div_cancel₀ _ ap.ne',mul_one]
      unfold T
      linarith only [k,nn,mul_le_mul_of_nonneg_left l (mul_pos (u.ap i) (u.tp i)).le]
    simp only [ite_eq_left (show i+1 ≤ m from lt),neg_sub_neg,ite_eq_right lt.ne,add_zero] at d ⊢
    have l := clipped (hp.total (a.ne i hi)) (hx.total (a.ne i hi))
      (hp.total (a.ne (i+1) lt)) (hx.total (a.ne (i+1) lt)) d
    have k := h.tilt (u:=u) hp hx (a.step _ lt).2 (a.ne _ lt) (a.step _ lt).1 (a.sub _ lt)
      (by norm_num : (0:ℝ) < 1/2) (t:=u.t i) (by linarith [u.tp i])
      (by rw [min_eq_left (u.tp i).le]; norm_num)
    unfold ratio
    linarith only [k,mul_le_mul_of_nonneg_left l (mul_pos (u.ap i) (u.tp i)).le]
  have l := telescope m (by norm_num : (0:ℝ) ≤ 1/2) bp.le step
  simp only [y,Nat.zero_le,Nat.not_succ_le_self,ite_true,ite_false,a.first,R,sum_add_distrib,
    sum_ite_eq',mem_range,Nat.lt_succ_self] at l
  have sum := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ a.size))
    (f:=u.regret X C p z) (fun j _ _ => h.nn hp j)
  rw [total_regret] at sum
  have top : (∑ j ∈ S, p j)*ratio x p S ≤ ∑ j ∈ S, x j :=
    (mul_le_mul_of_nonneg_left (min_le_right ..) bp.le).trans_eq (mul_div_cancel₀ _ bp.ne')
  unfold T at l
  linarith only [l,top,sum]

lemma Stable.drop [DecidableEq E] (st : u.Stable H X F C m p) (hh : Allow u X C m)
    (b : Bounded u X) (edges : Local X H F) (hp : Pos p)
    (he : e ∈ internal H F C) (ne : (H e).Nonempty) :
    (1-2/3*u.η)*price H p e - peak H (internal H (F.erase e) C) p ≤
      u.block H X F C m p - u.block H X (F.erase e) C m p := by
  obtain ⟨A,a⟩ := st.chain hh b edges hp he ne
  have low : u.baseCost X C m p + (1-2/3*u.η)*price H p e ≤ u.block H X F C m p := by
    apply u.le_block H hp
    intro x z hx hz
    have k := (peak_spec H _ x).2 e he
    have est := a.predict (u:=u) hz hp hx
    rw [baseCost,quote]
    unfold price at *
    linarith only [est,k]
  linarith only [low,u.block_upper H X (F.erase e) C m hp]

end
end Half.Root.Scale
