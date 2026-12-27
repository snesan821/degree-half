import Half.Compare

/-! Lemma 12 (a) of the paper: a label that is expensive at one test is expensive at another. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {m : ℕ} {u : Scale}
  {X : Dep V} {p q : V → ℝ} {C : Finset V} {H : E → Finset V} {e f : E} {F : Finset E}

def mix (p q : V → ℝ) := p + (1/100:ℝ) • q
def gap (u : Scale) (X : Dep V) (p q : V → ℝ) :=
  100 * (u.Pool X univ (mix p q) - u.Pool X univ p) - u.Pool X univ q

omit [Fintype V] [DecidableEq V] in
lemma mixing (hp : Pos p) (hq : Pos q) : Pos (mix p q) :=
  hp.plus (hq.scale (by norm_num))

lemma witness (u : Scale) (X : Dep V) (hp : Pos p) (hq : Pos q) :
    ∃ z, u.Fit X univ (mix p q) z ∧ u.billZ univ q z - u.Pool X univ q ≤ u.gap X p q := by
  obtain ⟨z,h,k⟩ := u.fresh X univ (mixing hp hq)
  rw [mix,billZ_plus,billZ_scale] at k
  have l : u.Pool X univ p ≤ u.billZ univ p z := h.lower hp
  exact ⟨z,h,by unfold gap mix; linarith⟩

lemma gap_nn (u : Scale) (X : Dep V) (hp : Pos p) (hq : Pos q) : 0 ≤ u.gap X p q := by
  obtain ⟨z,h,k⟩ := u.witness X hp hq
  exact (sub_nonneg.mpr (h.lower hq)).trans k

lemma unclip {P Q b : ℝ} (q : 0 < Q) (l : b ≤ P) (lt : Q < b) :
    b-Q ≤ (101/100)^2*b*(100/101 - min 1 (Q/(P+1/100*Q))) := by
  have bp := q.trans lt
  have r := div_le_div_of_nonneg_left q.le
    (by positivity : 0 < b+1/100*Q) (add_le_add_left l (1/100*Q))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((min_le_right ..).trans r) _) (by positivity : 0 ≤ (101/100:ℝ)^2*b))
  have eq : 100/101 - Q/(b+1/100*Q) = (100/101)*(b-Q)/(b+1/100*Q) := by
    field_simp
    ring
  rw [eq,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (b-Q)]

/-- One response label found at p works at any other normalized price q. -/
lemma Stable.transfer (st : u.Stable H X F C m p) (hh : Allow u X C m)
    (b : Bounded u X) (edges : Local X H F) (hp : Pos p) (hq : Pos q)
    (he : e ∈ internal H F C) (hf : f ∈ internal H F C)
    (ep : price H p e = 1) (eq : price H q e = 1)
    {a : ℝ} (pos : 0 < a) (one : a ≤ 1) (af : a ≤ price H p f) :
    a - 67/100*u.η - 5*u.gap X p q ≤ price H q f := by
  have nn := u.gap_nn X hp hq
  rcases le_or_gt a (price H q f) with h|lt
  · linarith [u.pos]
  have en : (H e).Nonempty := by
    by_contra! r
    simp [price,r] at ep
  have fn : (H f).Nonempty := by
    by_contra! r
    simp [price,r] at af
    linarith
  obtain ⟨Y,y⟩ := st.chain hh b edges hp he en
  obtain ⟨Z,z⟩ := st.chain hh b edges hp hf fn
  obtain ⟨w,fit,l⟩ := u.witness X hp hq
  have le (i : V) : p i ≤ mix p q i := by
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [hq i]
  have l1 := y.compare (u:=u) fit hq (mixing hp hq) le pos.le one (one.trans_eq ep.symm)
  have l2 := z.compare (u:=u) fit hq (mixing hp hq) le pos.le one af
  have anchor : ratio q (mix p q) (H e) = 100/101 := by
    change min 1 (price H q e / price H (mix p q) e) = _
    rw [mix,price_plus,price_scale,ep,eq]
    norm_num
  rw [anchor,abs_sub_comm] at l1
  have ac := mul_le_mul_of_nonneg_left (neg_le_abs (ratio q (mix p q) C - 100/101)) pos.le
  have bc := mul_le_mul_of_nonneg_left (neg_le_abs
    (ratio q (mix p q) (H f) - ratio q (mix p q) C)) pos.le
  have h : a-price H q f ≤ (101/100)^2*a*(100/101 - ratio q (mix p q) (H f)) := by
    change _ ≤ _ * (100/101 - min 1 (price H q f / price H (mix p q) f))
    rw [mix,price_plus,price_scale]
    exact unclip (hq.total fn) af lt
  linarith only [h,l1,l2,ac,bc,l,nn,u.pos]

end
end Half.Root.Scale
