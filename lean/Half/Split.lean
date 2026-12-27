import Half.Block

/-! Lemma 9 (a) and (b) of the paper: remove a set from a part and add a new part that may overlap it. -/

namespace Half.Root.Scale
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {i m : ℕ} {u : Scale} {H : E → Finset V}
  {X : Dep V} {F : Finset E} {p : V → ℝ} {C S U : Finset V}

lemma term_cap (a : Allow u X C i) (hp : Pos p) :
    u.α i * term C p p ≤ u.tax * decay i * (u.K * ∑ j ∈ C, p j) := by
  rcases C.eq_empty_or_nonempty with rfl|ne
  · simp [term]
  apply (mul_le_mul_of_nonneg_left (term_upper _ hp) (u.ap _).le).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hp.total ne).le
  have l := log_le_log (by exact_mod_cast ne.card_pos : (0:ℝ) < C.card)
    (by exact_mod_cast a.2.1 : (C.card:ℝ) ≤ u.Dsize i)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right l 1) (u.ap _).le).trans (u.terminal i)

lemma block_bound (a : Allow u X C m) (H : E → Finset V) (F : Finset E) (b : Bounded u X)
    (hp : Pos p) : u.block H X F C m p ≤ ((1+u.limit)*u.K+1)*(∑ j ∈ C, p j) := by
  have nn : 0 ≤ ∑ i ∈ C, p i := sum_nonneg fun i _ => (hp i).le
  have r : peak H (internal H F C) p ≤ ∑ i ∈ C, p i :=
    peak_le nn fun _ he => hp.sum_mono (mem_internal.mp he).2
  apply (u.block_upper _ _ _ _ _ hp).trans
  have save : u.h m + u.tax*decay m ≤ u.limit := by
    cases m with
    | zero => simp only [h,tax,limit,decay,pow_zero,ite_true]; split <;> norm_num
    | succ j =>
      simp only [h,tax,limit,Nat.succ_ne_zero,ite_false]
      split <;> linarith [decay_pos (j+1)]
  unfold baseCost fee
  linarith only [r,term_cap a hp,u.Pool_upper b C hp,
    mul_le_mul_of_nonneg_right save (mul_nonneg u.kp.le nn)]

/-- Replace C by two pieces with a common boundary. -/
structure Stable (u : Scale) (H : E → Finset V) (X : Dep V) (F : Finset E)
    (C : Finset V) (m : ℕ) (p : V → ℝ) : Prop where
  seed : u.simple → 0 < m → ∀ e ∈ internal H F C, ∃ v ∈ H e,
    M 1 * price H p e ≤ ∑ j ∈ C ∩ ball X v 1, p j
  split : ∀ S ⊆ C, ∀ U i, Allow u X U i → (∀ e ∈ internal H F C, H e ⊆ U ∨ H e ⊆ C \ S) →
    u.block H X F C m p ≤ u.block H X F U i p + u.block H X F (C \ S) m p

def mass (u : Scale) (p : V → ℝ) (S : Finset V) := u.K * ∑ j ∈ S, p j
def Wt (u : Scale) (X : Dep V) (i : ℕ) (p : V → ℝ) (S : Finset V) :=
  (u.h i + u.err i)*u.mass p S + u.Pool X S p

lemma restrict (u : Scale) (H : E → Finset V) (X : Dep V) (F : Finset E) (m : ℕ)
    (hp : Pos p) (s : S ⊆ C) : u.h m * u.mass p S + u.Pool X S p + u.block H X F (C \ S) m p ≤
      u.block H X F C m p := by
    apply u.le_block H hp
    intro x z hx hz
    have t := u.block_le H (F:=F) (m:=m) hp hx (hz.sub (sdiff_subset (t:=S)))
    have lt := mul_le_mul_of_nonneg_left (term_sub hp hx (show C \ S ⊆ C from sdiff_subset)) (u.ap m).le
    have ke := peak_sub (H:=H) (inside_mono (H:=H) (Subset.rfl (s:=F)) (show C \ S ⊆ C from sdiff_subset)) x
    have g := congrArg (fun r => u.fee m * r) (sum_sdiff s (f:=p))
    have l : u.Pool X S p ≤ u.billZ S p z := (hz.sub s).lower hp
    rw [mass,← mul_assoc,← fee]
    unfold quote at *
    linarith only [t,lt,ke,g,l,u.billZ_cut p z s]

lemma Stable.step (st : u.Stable H X F C m p) (hp : Pos p) (im : i < m) (base : u.simple → i ≠ 0)
    (s : S ⊆ C) (a : Allow u X U i) (cover : ∀ e ∈ internal H F C, H e ⊆ U ∨ H e ⊆ C \ S)
    (cap : ∀ e ∈ internal H F U, price H p e ≤ u.spare*decay i * u.mass p U) :
    u.Wt X i p S + u.gain i*u.mass p S ≤ u.Wt X i p U := by
  have lower := u.restrict H X F m hp s
  have r := peak_le (show 0 ≤ u.spare*decay i * u.mass p U by
    have sp : 0 < u.spare := by unfold spare; split <;> norm_num
    have := decay_pos i; have := u.kp
    exact mul_nonneg (by positivity) (mul_nonneg this.le (sum_nonneg fun j _ => (hp j).le))) cap
  have hi := u.block_upper H X F U i hp
  have g := mul_le_mul_of_nonneg_right (u.hgap im base)
    (show 0 ≤ u.mass p S from mul_nonneg u.kp.le (sum_nonneg fun j _ => (hp j).le))
  have k := term_cap a hp
  change _ ≤ _ * u.mass p U at k
  rw [baseCost,fee,mul_assoc,← mass] at hi
  have split := st.split S s U i a cover
  unfold Wt gain err
  unfold spare tax at *
  split_ifs at * <;> linarith only [lower,hi,r,k,split,g]

end
end Half.Root.Scale
