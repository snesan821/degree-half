import Half.Forecast

/-! The cost of a part at a given depth, equation (9) of the paper. -/

namespace Half.Root.Scale
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {i m : ℕ} (u : Scale) (H : E → Finset V)
  {X : Dep V} {F Y : Finset E} {p q x : V → ℝ} {C S : Finset V} {z : Labels V}

def quote (F : Finset E) (C : Finset V) (m : ℕ) (p x : V → ℝ) (z : Labels V) :=
  u.fee m * (∑ j ∈ C, p j) + u.billZ C p z + u.α m * term C p x + peak H (internal H F C) x

def baseCost (X : Dep V) (C : Finset V) (m : ℕ) (p : V → ℝ) :=
  u.fee m * (∑ j ∈ C, p j) + u.Pool X C p + u.α m * term C p p

def quotes (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (p : V → ℝ) : Set ℝ :=
  {r | ∃ x z, Pos x ∧ u.Fit X C x z ∧ r = u.quote H F C m p x z}
def block (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (p : V → ℝ) :=
  sInf (u.quotes H X F C m p)

lemma nonempty (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (hp : Pos p) :
    (u.quotes H X F C m p).Nonempty := by
  obtain ⟨z,h,_⟩ := u.fresh X C hp
  exact ⟨_,p,z,hp,h,rfl⟩

lemma le_block (hp : Pos p) {a : ℝ} (h : ∀ x z, Pos x → u.Fit X C x z →
    a ≤ u.quote H F C m p x z) : a ≤ u.block H X F C m p := by
  refine le_csInf (u.nonempty H X F C m hp) ?_
  rintro _ ⟨x,z,hx,hz,rfl⟩
  exact h _ _ hx hz

lemma quote_nn (hp : Pos p) (hx : Pos x) (hz : u.Fit X C x z) :
    0 ≤ u.quote H F C m p x z :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg (u.fee_nn _) (sum_nonneg fun _ _ => (hp _).le))
    ((u.Pool_nn X C hp).trans (hz.lower hp))) (mul_nonneg (u.ap m).le (term_nn C hp hx)))
    (peak_spec _ _ _).1

lemma block_le (hp : Pos p) (hx : Pos x) (hz : u.Fit X C x z) :
    u.block H X F C m p ≤ u.quote H F C m p x z := by
  unfold block
  refine csInf_le ?_ ⟨x,z,hx,hz,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨x,z,hx,hz,rfl⟩
  exact u.quote_nn H hp hx hz

lemma block_nn (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (hp : Pos p) :
    0 ≤ u.block H X F C m p := u.le_block H hp fun _ _ => u.quote_nn H hp

lemma block_upper (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (hp : Pos p) :
    u.block H X F C m p ≤ u.baseCost X C m p + peak H (internal H F C) p := by
  obtain ⟨z,h,e⟩ := u.fresh X C hp
  apply (u.block_le H hp hp h).trans_eq
  rw [quote,e]; rfl

omit [DecidableEq V] in
lemma quote_scale (F : Finset E) (C : Finset V) (m : ℕ) (p x : V → ℝ) (z : Labels V)
    {c : ℝ} (hc : 0 < c) : u.quote H F C m (c • p) (c • x) z = c * u.quote H F C m p x z := by
  rw [quote,quote,billZ_scale,term_scale _ _ _ hc,peak_scale hc]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
  ring

lemma block_scale (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (hp : Pos p)
    {c : ℝ} (hc : 0 < c) : u.block H X F C m (c • p) = c * u.block H X F C m p := by
  apply le_antisymm
  · rw [mul_comm,← div_le_iff₀ hc]
    apply u.le_block H hp
    intro x z hx hz
    rw [div_le_iff₀ hc,mul_comm,← u.quote_scale H _ _ _ _ _ _ hc]
    exact u.block_le H (hp.scale hc) (hx.scale hc) (hz.scale hc)
  apply u.le_block H (hp.scale hc)
  intro x z hx hz
  apply le_trans (mul_le_mul_of_nonneg_left
    (u.block_le H hp (hx.scale (inv_pos.mpr hc)) (hz.scale (inv_pos.mpr hc))) hc.le)
  rw [← u.quote_scale H _ _ _ _ _ _ hc,smul_inv_smul₀ hc.ne']

lemma block_sub (X : Dep V) (s : Y ⊆ F) (C : Finset V) (m : ℕ) (hp : Pos p) :
    u.block H X Y C m p ≤ u.block H X F C m p := by
  apply u.le_block H hp
  intro x z hx hz
  exact (u.block_le H hp hx hz).trans (add_le_add le_rfl (peak_sub (inside_mono s Subset.rfl) x))

lemma block_plus (X : Dep V) (F : Finset E) (C : Finset V) (m : ℕ) (hp : Pos p) (hq : Pos q) :
    u.block H X F C m p + u.block H X F C m q ≤ u.block H X F C m (p+q) := by
  by_cases empty : C = ∅
  · subst C
    have z (p : V → ℝ) (h : Pos p) : u.block H X F ∅ m p = 0 := by
      refine le_antisymm ((u.block_upper H X F ∅ m h).trans ?_) (u.block_nn H _ _ _ _ h)
      have k : peak H (internal H F ∅) p ≤ 0 := peak_le le_rfl fun e he => by
        simp [price,subset_empty.mp (mem_internal.mp he).2]
      simpa [baseCost,Pool,term,show ∀ i, (graph u X i).L ∅ p = 0 from fun i => by
        obtain ⟨z,hz⟩ := (graph u X i).exists_min h ∅; simp [(graph u X i).L_eq h hz,cost]] using k
    rw [z _ hp,z _ hq,z _ (hp.plus hq),zero_add]
  have ne := nonempty_iff_ne_empty.mpr empty
  apply u.le_block H (hp.plus hq)
  intro x z hx hz
  let a := ∑ i ∈ C, p i
  let b := ∑ i ∈ C, q i
  let c := ∑ i ∈ C, (p+q) i
  have ha : 0 < a := hp.total ne
  have hb : 0 < b := hq.total ne
  have hc : 0 < c := (hp.plus hq).total ne
  let y := c⁻¹ • x
  have hy : Pos y := hx.scale (inv_pos.mpr hc)
  have gy := hz.scale (inv_pos.mpr hc)
  apply (add_le_add (u.block_le H hp (hy.scale ha) (gy.scale ha))
    (u.block_le H hq (hy.scale hb) (gy.scale hb))).trans_eq
  have l := term_add C p q y hp hq
  change term C p (a • y) + term C q (b • y) = term C (p+q) (c • y) at l
  have id : c • y = x := smul_inv_smul₀ hc.ne' x
  rw [id] at l
  have h : peak H (internal H F C) x = c * peak H (internal H F C) y := by rw [← peak_scale hc,id]
  rw [quote,quote,quote,peak_scale ha,peak_scale hb,h,← l,billZ_plus]
  change _ + _ = u.fee m * c + _ + _ + _
  rw [show c = a+b by simp [a,b,c,sum_add_distrib]]
  unfold a b
  ring

end
end Half.Root.Scale
