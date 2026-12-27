import Half.Potential

/-! Maker's strategy, Lemma 13 of the paper. -/

namespace Half
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {F M B Y : Finset E}

/-- Maker, who is to move, can force `C` on the two final sets of labels. -/
inductive Forces (C : Finset E → Finset E → Prop) : Finset E → Finset E → Finset E → Prop where
  | done {M B : Finset E} (win : C M B) : Forces C ∅ M B
  | play {F M B : Finset E} (e : E) (he : e ∈ F)
      (all : ∀ R, Reply (F.erase e) R → Forces C ((F.erase e) \ R) (insert e M) (B ∪ R)) :
      Forces C F M B

namespace Root.Test
noncomputable section
variable {H : E → Finset V} {e f : E} {w : ℝ}

omit [Fintype V] in
lemma add_move (H : E → Finset V) (h : e ∉ M) :
    taken H (insert e M) = taken H M + hit (H e) := by
  funext i
  have k : e ∉ M.filter (fun a => i ∈ H a) := fun he => h (mem_filter.mp he).1
  by_cases h' : i ∈ H e <;> simp [hit,taken,degree,filter_insert,h',card_insert_of_notMem k]

omit [Fintype V] in
lemma remove_move (H : E → Finset V) (he : e ∈ F) :
    taken H (F.erase e) = taken H F - hit (H e) := by
  have a := add_move H (notMem_erase e F)
  rw [insert_erase he] at a
  exact eq_sub_of_add_eq a.symm

omit [Fintype V] [DecidableEq E] in
lemma pair_size (s : Scale.Simple H Y) (he : e ∈ Y) : (H e).card = 2 := by
  obtain ⟨i,j,h,k⟩ := s.1 e he
  simp [k,h]

def success (H : E → Finset V) (w : ℝ) (M B : Finset E) :=
  ∃ i, w ≤ taken H M i - taken H B i

def ready (u : Test w) (x t : V → ℝ) (F : Finset E) :=
  (∃ i, w ≤ x i) ∨ (0 ≤ u.total x t ∧ (F = ∅ → 0 < u.total x t))

lemma pick (s : Scale.Simple H F) (u : Test w) (ne : F.Nonempty)
    {x : V → ℝ} (h : ready u x (taken H F) F) :
    ∃ e ∈ F, ∀ R, Reply (F.erase e) R →
      ready u (x+hit (H e)-taken H R) (taken H ((F.erase e) \ R)) ((F.erase e) \ R) := by
  have single (f : E) : taken H {f} = hit (H f) := by
    funext i
    by_cases k : i ∈ H f <;> simp [taken,degree,hit,k,filter_singleton]
  by_cases done : ∃ i, w ≤ x i
  · obtain ⟨i,hi⟩ := done
    have p : ∃ e ∈ F, ∀ f ∈ F, i ∈ H f → i ∈ H e := by
      by_cases k : ∃ e ∈ F, i ∈ H e
      · obtain ⟨e,he,hv⟩ := k
        exact ⟨e,he,fun _ _ _ => hv⟩
      obtain ⟨e,he⟩ := ne
      exact ⟨e,he,fun f hf hv => False.elim (k ⟨f,hf,hv⟩)⟩
    obtain ⟨e,he,hv⟩ := p
    refine ⟨e,he,fun R hr => Or.inl ⟨i,?_⟩⟩
    rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · simp [hit,taken,degree]
      split <;> linarith
    rw [single]
    by_cases hf' : i ∈ H f
    · simpa [hit,hf',hv _ (mem_of_mem_erase hf) hf']
    simp [hit,hf']
    split <;> linarith
  have base := (h.resolve_left done).1
  push Not at done
  obtain ⟨e,he,best⟩ := exists_max_image F (fun a => u.bid x (taken H F) (H a)) ne
  refine ⟨e,he,fun R hr => ?_⟩
  rcases hr with ⟨empty,rfl⟩|⟨f,hf,rfl⟩
  · left
    have z : taken H ∅ = 0 := by funext i; simp [taken,degree]
    rw [z,sub_zero]
    by_contra! low
    have k : taken H F = hit (H e) := by
      have u := remove_move H he
      rw [empty,z] at u
      exact sub_eq_zero.mp u.symm
    rw [k] at base
    exact (u.lone (card_pos.mp (by rw [pair_size s he]; decide)) low).not_ge base
  right
  rw [sdiff_singleton_eq_erase,remove_move H hf,remove_move H he,single]
  have hf' := mem_of_mem_erase hf
  have diff : H e ≠ H f :=
    fun eq => (mem_erase.mp hf).1 (s.2 hf' he eq.symm)
  have rem (i : V) : ∃ n : ℕ, taken H F i - hit (H e) i - hit (H f) i = n := by
    refine ⟨degree H ((F.erase e).erase f) i,?_⟩
    change _ = taken H ((F.erase e).erase f) i
    rw [remove_move H hf,remove_move H he]; rfl
  have r := base.trans_lt (u.rise done (pair_size s he) (pair_size s hf') diff (best f hf') rem)
  exact ⟨r.le,fun _ => r⟩

lemma force (s : Scale.Simple H Y) (u : Test w) (pos : Position Y F M B)
    (h : ready u (taken H M - taken H B) (taken H F) F) : Forces (success H w) F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|non
    · apply Forces.done
      have win : ∃ i, w ≤ (taken H M - taken H B) i := by
        by_contra bad
        have a := (h.resolve_left bad).2 rfl
        push Not at bad
        rw [show taken H ∅ = 0 by funext i; simp [taken,degree]] at a
        exact (u.last bad).not_gt a
      exact win
    have sub : F ⊆ Y := by rw [← pos.all]; exact subset_union_left.trans subset_union_left
    obtain ⟨e,he,good⟩ := pick (s.sub sub) u non h
    refine .play e he fun R hr => ih _
      ⟨sdiff_subset.trans (erase_subset e F),fun k => notMem_erase e F (mem_sdiff.mp (k he)).1⟩
      (pos.next he hr) ?_
    have plus : taken H (B ∪ R) = taken H B + taken H R := by
      have dis : Disjoint B R := by
        rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
        · simp
        exact pos.fb.symm.mono_right (singleton_subset_iff.mpr (mem_of_mem_erase hf))
      funext i
      simp only [taken,degree,filter_union,card_union_of_disjoint
        (dis.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add,Pi.add_apply]
    rw [add_move H (disjoint_left.mp pos.fm he),plus,
      show taken H M + hit (H e) - (taken H B + taken H R) =
        taken H M - taken H B + hit (H e) - taken H R by abel]
    exact good R hr

end
end Root.Test

end Half
