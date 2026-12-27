import Half.Expo

/-! If Breaker cannot keep every lead at most `k` after every round, Maker can finish with a
lead of at least `k + 1`: she reaches such a lead and then plays at that vertex. -/
namespace Half
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Maker, who is to move, can reach a position, now or after a later round, in which `C`
fails. -/
inductive Breaks (C : Finset E → Finset E → Finset E → Prop) :
    Finset E → Finset E → Finset E → Prop where
  | now {F M B : Finset E} (h : ¬ C F M B) : Breaks C F M B
  | play {F M B : Finset E} (e : E) (he : e ∈ F)
      (all : ∀ R, Reply (F.erase e) R → Breaks C ((F.erase e) \ R) (insert e M) (B ∪ R)) :
      Breaks C F M B

lemma breaks_or_keeps (C : Finset E → Finset E → Finset E → Prop) (F M B : Finset E) :
    Breaks C F M B ∨ Keeps C F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    by_cases c : C F M B
    swap
    · exact .inl (.now c)
    by_cases h : ∃ e ∈ F, ∀ R, Reply (F.erase e) R →
        Breaks C ((F.erase e) \ R) (insert e M) (B ∪ R)
    · obtain ⟨e,he,all⟩ := h
      exact .inl (.play e he all)
    push Not at h
    choose! R legal bad using h
    refine .inr (.intro c R legal fun e he => ?_)
    exact (ih _ ⟨sdiff_subset.trans (erase_subset e F),
      fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩ _ _).resolve_left (bad e he)

/-- Once the lead at `v` is at least `w`, Maker keeps it by playing at `v` while she can. -/
lemma freeze {H : E → Finset V} {X : Finset E} (v : V) (w : ℝ) :
    ∀ F M B : Finset E, Position X F M B → w ≤ (degree H M v : ℝ) - degree H B v →
      Forces (fun M B => ∃ v, w ≤ (degree H M v : ℝ) - degree H B v) F M B := by
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro M B pos lead
    rcases F.eq_empty_or_nonempty with rfl|ne
    · exact .done ⟨v,lead⟩
    have pick : ∃ e ∈ F, (v ∈ H e ∨ ∀ f ∈ F, v ∉ H f) := by
      by_cases k : ∃ e ∈ F, v ∈ H e
      · obtain ⟨e,he,hv⟩ := k
        exact ⟨e,he,.inl hv⟩
      · obtain ⟨e,he⟩ := ne
        exact ⟨e,he,.inr fun f hf hv => k ⟨f,hf,hv⟩⟩
    obtain ⟨e,he,good⟩ := pick
    have eM : e ∉ M := fun m => disjoint_left.mp pos.fm he m
    refine .play e he fun R hR => ?_
    apply ih _ ⟨sdiff_subset.trans (erase_subset e F),
      fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩ _ _ (pos.next he hR)
    rw [Root.Expo.degree_insert H eM]
    rcases hR with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · rw [union_empty]
      push_cast
      split_ifs <;> linarith
    · have fF : f ∈ F := (mem_erase.mp hf).2
      have fB : f ∉ B := fun m => disjoint_left.mp pos.fb fF m
      rw [union_singleton,Root.Expo.degree_insert H fB]
      push_cast
      rcases good with hv|none
      · rw [ite_eq_left hv]
        split_ifs <;> linarith
      · rw [ite_eq_right (none e he),ite_eq_right (none f fF)]
        linarith

/-- From "Breaker cannot keep the lead at most `k`" to "Maker finishes with lead `k + 1`". -/
theorem finish_lead (H : E → Finset V) (X : Finset E) (k : ℕ)
    (h : ¬ Keeps (fun _ M B => ∀ v, (degree H M v : ℝ) - degree H B v ≤ k) X ∅ ∅) :
    Forces (fun M B => ∃ v, (k:ℝ) + 1 ≤ (degree H M v : ℝ) - degree H B v) X ∅ ∅ := by
  have br := (breaks_or_keeps _ X ∅ ∅).resolve_right h
  have go : ∀ F M B,
      Breaks (fun _ M B => ∀ v, (degree H M v : ℝ) - degree H B v ≤ k) F M B →
      Position X F M B →
      Forces (fun M B => ∃ v, (k:ℝ) + 1 ≤ (degree H M v : ℝ) - degree H B v) F M B := by
    intro F M B b
    induction b with
    | @now F' M' B' hn =>
      intro pos
      push Not at hn
      obtain ⟨v,hv⟩ := hn
      refine freeze v _ _ _ _ pos ?_
      have a : ((degree H B' v + k : ℕ) : ℝ) < degree H M' v := by push_cast; linarith
      have b : degree H B' v + k + 1 ≤ degree H M' v := by exact_mod_cast a
      have c : ((degree H B' v + k + 1 : ℕ) : ℝ) ≤ degree H M' v := by exact_mod_cast b
      push_cast at c
      linarith
    | play e he _ ih =>
      intro pos
      exact .play e he fun R hR => ih R hR (pos.next he hR)
  exact go _ _ _ br (begin_play X)

end Half
