import Half.Heavy

/-! The chain of sets (13) of the paper and the sum over its steps. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {i m : ℕ} {u : Scale} {H : E → Finset V}
  {X : Dep V} {F : Finset E} {p : V → ℝ} {C S : Finset V} {e : E} {A : ℕ → Finset V}

structure Chain (u : Scale) (X : Dep V) (p : V → ℝ) (C : Finset V) (m : ℕ)
    (S : Finset V) (A : ℕ → Finset V) : Prop where
  first : A 0 = S
  size : m ≤ Fintype.card V
  sub : ∀ i, i ≤ m → A i ⊆ C
  ne : ∀ i, i ≤ m → (A i).Nonempty
  grow : ∀ i, i ≤ m → M i * (∑ j ∈ S, p j) ≤ ∑ j ∈ A i, p j
  step : ∀ i, i < m → A i ⊆ A (i+1) ∧ (graph u X i).Clique (A (i+1))
  last : (graph u X m).Clique C

lemma Stable.chain (st : u.Stable H X F C m p) (hh : Allow u X C m)
    (b : Bounded u X) (edges : Local X H F) (hp : Pos p)
    (he : e ∈ internal H F C) (ne : (H e).Nonempty) :
    ∃ A, u.Chain X p C m (H e) A := by
  obtain ⟨v,hv,seed⟩ := st.chooseCenter he ne
  let A := fun i => if i = 0 then H e else C ∩ ball X v (u.start i)
  have eq (i : ℕ) : A (i+1) = C ∩ ball X v (u.rad i) := by simp [A,start]
  have base : H e ⊆ C ∩ ball X v (u.start 0) := subset_inter (mem_internal.mp he).2
    (fun _ hw => next.mpr (edges _ (mem_internal.mp he).1 _ hv hw))
  refine ⟨A,by simp [A],hh.1,?_,?_,?_,?_,hh.2.2⟩
  · intro i _
    unfold A
    split
    · exact (mem_internal.mp he).2
    exact inter_subset_left
  · intro i _
    exact ⟨v,by unfold A; split; exact hv; exact mem_inter.mpr ⟨(mem_internal.mp he).2 hv,center ..⟩⟩
  · intro i hi
    unfold A
    split
    · subst i; simp [M]
    exact st.heavy hh b edges hp he hv seed hi
  intro i hi
  rw [eq]
  refine ⟨?_,(allow_ball (S:=C ∩ ball X v (u.rad i)) b ((Nat.le_of_lt hi).trans hh.1)
    inter_subset_right).2.2⟩
  have s : A i ⊆ C ∩ ball X v (u.start i) := by
    unfold A
    split
    · subst i; exact base
    exact Subset.rfl
  exact s.trans (inter_subset_inter Subset.rfl (ball_mono _ _ (by have := u.fit_steps i; omega)))

def ratio (x p : V → ℝ) (S : Finset V) := min 1 ((∑ j ∈ S, x j)/(∑ j ∈ S, p j))

lemma pay_step {b P δ c E : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (e : 0 ≤ E)
    (big : M i * b ≤ P) (bound : 0 < δ → u.α i * u.t i * (P * (δ-c)) ≤ E) :
    b * δ ≤ c*b + E := by
  rcases le_or_gt δ c with l|l
  · linarith only [mul_le_mul_of_nonneg_left l hb,e]
  have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right big (sub_nonneg.mpr l.le))
    (mul_pos (u.ap i) (u.tp i)).le
  have r' := mul_le_mul_of_nonneg_right (u.pay i).ge (mul_nonneg hb (sub_nonneg.mpr l.le))
  linarith only [a,r',bound (hc.trans_lt l)]

lemma telescope {b c : ℝ} {R y : ℕ → ℝ} (m : ℕ) (hn : 0 ≤ c) (hb : 0 ≤ b)
    (step : ∀ i, i ≤ m → b*(y i - y (i+1)) ≤ c*u.t i*b + R i) :
    b*(y 0 - y (m+1)) ≤ c*(4/3*u.η)*b + ∑ i ∈ range (m+1), R i := by
  have s := sum_le_sum (s:=range (m+1)) fun i hi => step i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← mul_sum,sum_range_sub',sum_add_distrib,← sum_mul,← mul_sum] at s
  apply s.trans
  refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn) hb) le_rfl
  simp only [t,weight,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (geom (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) (m+1)) u.pos.le]

end
end Half.Root.Scale
