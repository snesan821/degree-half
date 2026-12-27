import Half.Pool

/-! The cost `T` of a forecast in the cost of a part. -/

namespace Half.Root
open Finset Real
noncomputable section

def line (p x P : ℝ) := x - p * log (x/P)

lemma line_est {p x P t : ℝ} (hp : 0 < p) (hx : 0 < x) (hP : 0 < P) (ht : 0 ≤ t) :
    t*(p-x) - 1/2*t^2*p ≤ line p x P - line p p P := by
  have h : 0 < 1+t := by linarith
  have a := log_le_sub_one_of_pos (show 0 < (1+t)*(x/p) by positivity)
  rw [log_mul h.ne' (by positivity),log_div hx.ne' hp.ne'] at a
  have b := mul_le_mul_of_nonneg_left a hp.le
  rw [mul_sub,mul_left_comm p (1+t),mul_div_cancel₀ _ hp.ne'] at b
  rw [line,line,log_div hx.ne' hP.ne',log_div hp.ne' hP.ne']
  linarith only [b,mul_le_mul_of_nonneg_left (log_lower (by norm_num : (0:ℝ) < 1/2) (t:=t) (by linarith) (by rw [min_eq_left ht]; norm_num)) hp.le]

lemma line_nn {p x P : ℝ} (hp : 0 < p) (hx : 0 < x) (le : p ≤ P) : 0 ≤ line p x P := by
  have a := line_est hp hx (hp.trans_le le) (t:=0) (by norm_num)
  have b := log_nonpos (div_pos hp (hp.trans_le le)).le ((div_le_one (hp.trans_le le)).mpr le)
  unfold line at *
  linarith only [a,hp,mul_nonpos_of_nonneg_of_nonpos hp.le b]

variable {V : Type} {p q x : V → ℝ} {S C : Finset V}
def term (C : Finset V) (p x : V → ℝ) := ∑ i ∈ C, line (p i) (x i) (∑ j ∈ C, p j)

lemma term_nn (C : Finset V) (hp : Pos p) (hx : Pos x) : 0 ≤ term C p x :=
  sum_nonneg fun i hi => line_nn (hp i) (hx i) (hp.le_total hi)

lemma term_est (s : S ⊆ C) (hp : Pos p) (hx : Pos x) {t : ℝ} (ht : 0 ≤ t) :
    t*((∑ i ∈ S, p i)-(∑ i ∈ S, x i)) - 1/2*t^2*(∑ i ∈ S, p i) ≤ term C p x - term C p p := by
  simp only [term,← sum_sub_distrib,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s ?_)
  · exact sum_le_sum (fun i hi => line_est (hp i) (hx i) (hp.total ⟨_,s hi⟩) ht)
  intro i hi _
  simpa using line_est (hp i) (hx i) (hp.total ⟨_,hi⟩) (t:=0) (by norm_num)

lemma term_min (C : Finset V) (hp : Pos p) (hx : Pos x) : term C p p ≤ term C p x :=
  by simpa using term_est (S:=C) Subset.rfl hp hx (t:=0) (by norm_num)

lemma term_upper (C : Finset V) (hp : Pos p) :
    term C p p ≤ (1+log C.card)*(∑ j ∈ C, p j) := by
  rcases C.eq_empty_or_nonempty with rfl|ne
  · simp [term]
  let P := ∑ i ∈ C, p i
  have hP : 0 < P := hp.total ne
  have hn : (0:ℝ) < C.card := by exact_mod_cast ne.card_pos
  have one (i : V) (_hi : i ∈ C) :
      line (p i) (p i) P ≤ P / C.card + log C.card * p i := by
    have h := hp i
    have a := log_le_sub_one_of_pos (show 0 < (P / C.card) / p i by positivity)
    rw [log_div (by positivity) h.ne',log_div hP.ne' hn.ne'] at a
    have b := mul_le_mul_of_nonneg_left a h.le
    rw [mul_sub _ _ 1,mul_div_cancel₀ _ h.ne'] at b
    rw [line,log_div h.ne' hP.ne']
    linarith
  apply (sum_le_sum one).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne',← mul_sum]
  unfold P
  rw [add_mul,one_mul]

lemma term_sub (hp : Pos p) (hx : Pos x) (s : S ⊆ C) : term S p x ≤ term C p x := by
  unfold term
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun i hi _ => line_nn (hp i) (hx i)
    (hp.le_total hi)))
  apply sum_le_sum
  intro i hi
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left (log_le_log (div_pos (hx i) (hp.total ⟨_,s hi⟩))
    (div_le_div_of_nonneg_left (hx i).le (hp.total ⟨_,hi⟩) (hp.sum_mono s))) (hp i).le

lemma line_scale {p x P c : ℝ} (h : 0 < c) :
    line (c*p) (c*x) (c*P) = c * line p x P := by
  rw [line,line,mul_div_mul_left _ _ h.ne']; ring

lemma term_scale (C : Finset V) (p x : V → ℝ) {c : ℝ} (h : 0 < c) :
    term C (c • p) (c • x) = c * term C p x := by
  simp only [term,Pi.smul_apply,smul_eq_mul,← mul_sum,line_scale h]

lemma term_add (C : Finset V) (p q x : V → ℝ) (hp : Pos p) (hq : Pos q) :
    term C p ((∑ j ∈ C, p j) • x) + term C q ((∑ j ∈ C, q j) • x) =
      term C (p+q) ((∑ j ∈ C, (p+q) j) • x) := by
  rcases C.eq_empty_or_nonempty with rfl|ne
  · simp [term]
  simp only [term,line,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (hp.total ne).ne',
    mul_div_cancel_left₀ _ (hq.total ne).ne',mul_div_cancel_left₀ _ ((hp.plus hq).total ne).ne']
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,sum_add_distrib]
  ring

end
end Half.Root
