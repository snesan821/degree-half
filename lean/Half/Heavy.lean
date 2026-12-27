import Half.Split

/-! Lemma 10 of the paper: balls inside a part are heavy. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] {i m : ℕ} {u : Scale} {H : E → Finset V}
  {X : Dep V} {F : Finset E} {p : V → ℝ} {C : Finset V} {e : E} {v : V}

lemma starts (u : Scale) (i : ℕ) : 1 ≤ u.start i := by
  cases i with
  | zero => exact le_rfl
  | succ j =>
    rw [start,rad]
    split_ifs <;> exact Nat.succ_le_of_lt (by positivity)

/-- A small terminal ball caps every label in the interior, via the previous scale
recentered at a vertex of that label. -/
lemma cap_calc {A B R : ℝ} (nn : 0 ≤ A) (init : M i * A ≤ B)
    (direct : R ≤ B) (nearby : i ≠ 0 → M i * R ≤ M (i+1) * A) :
    R ≤ u.spare * decay i * (u.K * B) := by
  have bn : 0 ≤ B := le_trans (mul_nonneg (by unfold M; positivity) nn) init
  have k := mul_le_mul_of_nonneg_right u.Kbig.2 bn
  cases i with
  | zero => norm_num [decay]; linarith
  | succ j =>
    have l := nearby (by omega)
    have ap : 0 < M (j+1) := by unfold M; positivity
    have r : R ≤ 128*A := by
      apply le_of_mul_le_mul_left _ ap
      rw [M,M,pow_succ (128:ℝ) (j+1)] at l
      unfold M; linarith
    have big : 128 ≤ 3 * decay (j+1) * M (j+1) := by
      rw [decay,M,mul_assoc,← mul_pow,pow_succ]
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1/3*128) (n:=j)]
    linarith only [mul_le_mul_of_nonneg_right big nn,r,
      mul_le_mul_of_nonneg_left init (decay_pos (j+1)).le,
      mul_le_mul_of_nonneg_left k (decay_pos (j+1)).le]

lemma Stable.chooseCenter (st : u.Stable H X F C m p)
    (he : e ∈ internal H F C) (ne : (H e).Nonempty) :
    ∃ v ∈ H e, u.simple → 0 < m → M 1 * price H p e ≤ ∑ j ∈ C ∩ ball X v 1, p j := by
  by_cases h : u.simple ∧ 0 < m
  · obtain ⟨v,hv,k⟩ := st.seed h.1 h.2 e he
    exact ⟨v,hv,fun _ _ => k⟩
  obtain ⟨v,hv⟩ := ne
  exact ⟨v,hv,fun a b => (h ⟨a,b⟩).elim⟩

lemma Stable.heavy (st : u.Stable H X F C m p) (hh : Allow u X C m)
    (b : Bounded u X) (edges : Local X H F) (hp : Pos p)
    (he : e ∈ internal H F C) (hv : v ∈ H e)
    (seed : u.simple → 0 < m → M 1 * price H p e ≤ ∑ j ∈ C ∩ ball X v 1, p j)
    (im : i ≤ m) :
    M i * price H p e ≤ ∑ j ∈ C ∩ ball X v (u.start i), p j := by
  induction i generalizing v e with
  | zero =>
    simp only [M,pow_zero,one_mul]
    exact hp.sum_mono (subset_inter (mem_internal.mp he).2
      (fun _ hw => next.mpr (edges _ (mem_internal.mp he).1 _ hv hw)))
  | succ i ih =>
    have base : (u.simple → i ≠ 0) ∨ ¬ (u.simple → i ≠ 0) := em _
    rcases base with base|base
    case inr =>
      push Not at base
      obtain ⟨k,rfl⟩ := base
      simpa [start,rad,k] using seed k im
    have old := ih he hv seed (by omega)
    let S := fun a => C ∩ ball X v (u.start i + a)
    have mono : Monotone S := fun _ _ h => inter_subset_inter Subset.rfl
      (ball_mono _ _ (Nat.add_le_add_left h _))
    have sub : S (u.steps i) ⊆ C ∩ ball X v (u.start (i+1)) := by
      have k := u.fit_steps i
      rw [start]
      exact inter_subset_inter Subset.rfl (ball_mono _ _ (by omega))
    have init : M i * price H p e ≤ ∑ j ∈ S 0, p j := old
    by_contra! bad
    have step (a : ℕ) (ha : a < u.steps i) :
        u.Wt X i p (S a) + u.gain i*u.mass p (S a) ≤ u.Wt X i p (S (a+1)) := by
      have ss : S (a+1) ⊆ C ∩ ball X v (u.rad i) := (mono ha).trans sub
      apply st.step hp im base inter_subset_left
        (allow_ball b ((Nat.le_of_lt im).trans hh.1) (ss.trans inter_subset_right))
      · intro f hf
        have inside := (mem_internal.mp hf).2
        by_cases meet : ∃ w ∈ H f, w ∈ S a
        · obtain ⟨w,hw,ws⟩ := meet
          left
          intro j hj
          apply mem_inter.mpr
          refine ⟨inside hj,?_⟩
          rw [← Nat.add_assoc,ball]
          exact mem_biUnion.mpr ⟨w,(mem_inter.mp ws).2,edges _ (mem_internal.mp hf).1 _ hw hj⟩
        exact Or.inr fun w hw => mem_sdiff.mpr ⟨inside hw,fun h => meet ⟨w,hw,h⟩⟩
      intro f hf
      have inside := (mem_internal.mp hf).2
      apply cap_calc (u:=u) (price_nn hp H e) (init.trans (hp.sum_mono (mono (Nat.zero_le _))))
        (hp.sum_mono inside)
      intro ne
      rcases (H f).eq_empty_or_nonempty with empty|⟨w,hw⟩
      · simp only [price,empty,sum_empty,mul_zero]
        exact mul_nonneg (by unfold M; positivity) (sum_nonneg fun j _ => (hp j).le)
      have le : u.start i + (a+1) + u.start i ≤ u.rad i := by
        have x : u.start i + u.steps i + u.start i ≤ u.rad i := by
          cases i with
          | zero => contradiction
          | succ i => exact u.more i
        omega
      have full := inside_mono (H:=H) (Subset.rfl (s:=F))
        (show S (a+1) ⊆ C from inter_subset_left) hf
      obtain ⟨w',hw',ws⟩ := st.chooseCenter full ⟨w,hw⟩
      have back := ih full hw' ws (by omega)
      have reach : ball X w' (u.start i) ⊆ ball X v (u.start (i+1)) :=
        (ball_trans (mem_inter.mp (inside hw')).2).trans (ball_mono _ _ le)
      exact (back.trans (hp.sum_mono (inter_subset_inter Subset.rfl reach))).trans bad.le
    have out := amplify (b:=u.K * (M i * price H p e)) base
      (mul_nonneg u.kp.le (mul_nonneg (by unfold M; positivity) (price_nn hp _ _)))
      (mul_le_mul_of_nonneg_left init u.kp.le)
      (fun a => le_add_of_nonneg_right (u.Pool_nn X (S a) hp))
      (by
        intro a
        have h := u.Pool_upper b (S a) hp
        change _ ≤ u.mass p (S a) at h
        linarith only [h]) step
    have lt := mul_lt_mul_of_pos_left bad u.kp
    unfold mass M at out
    unfold M at lt
    rw [pow_succ] at lt
    have lb := mul_le_mul_of_nonneg_left (hp.sum_mono sub) u.kp.le
    linarith only [out,lt,lb]

end
end Half.Root.Scale
