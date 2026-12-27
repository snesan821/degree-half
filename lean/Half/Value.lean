import Half.Threshold
import Half.Minimum

/-! The two players' strategies are compared. The game is determined, so the best results of
the two players on a regular graph add up to the degree. -/

namespace Half
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E] {F M B X : Finset E}

/-- Positions reached in play can be added to any condition that Breaker keeps. -/
lemma Keeps.position {C : Finset E → Finset E → Finset E → Prop} (h : Keeps C F M B)
    (pos : Position X F M B) : Keeps (fun F M B => C F M B ∧ Position X F M B) F M B := by
  induction h with
  | intro now R legal _ ih =>
    exact .intro ⟨now,pos⟩ R legal fun e he => ih e he (pos.next he (legal e he))

lemma Forces.weaken {C C' : Finset E → Finset E → Prop} (h : Forces C F M B)
    (weak : ∀ M B, C M B → C' M B) : Forces C' F M B := by
  induction h with
  | done win => exact .done (weak _ _ win)
  | play e he _ ih => exact .play e he ih

/-- Play the two strategies against each other. -/
lemma Forces.meet {P : Finset E → Finset E → Prop} {Q : Finset E → Finset E → Finset E → Prop}
    (h : Forces P F M B) (k : Keeps Q F M B) : ∃ A D, P A D ∧ Q ∅ A D := by
  induction h with
  | done win =>
    cases k with
    | intro now => exact ⟨_,_,win,now⟩
  | play e he _ ih =>
    cases k with
    | intro _ R legal later => exact ih (R e) (legal e he) (later e he)

/-- One of the two players has a winning strategy. -/
lemma determined (C : Finset E → Finset E → Prop) (F M B : Finset E) :
    Forces C F M B ∨ Keeps (fun F M B => F = ∅ → ¬ C M B) F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · by_cases c : C M B
      · exact .inl (.done c)
      exact .inr (.intro (fun _ => c) (fun _ => ∅) (by simp) (by simp))
    by_cases h : ∃ e ∈ F, ∀ R, Reply (F.erase e) R →
        Forces C ((F.erase e) \ R) (insert e M) (B ∪ R)
    · obtain ⟨e,he,all⟩ := h
      exact .inl (.play e he all)
    push Not at h
    choose! R legal bad using h
    refine .inr (.intro (fun z => absurd z ne.ne_empty) R legal fun e he => ?_)
    exact (ih _ ⟨sdiff_subset.trans (erase_subset e F),
      fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩ _ _).resolve_left (bad e he)

/-! ### Breaker's score cannot exceed half the degree -/

private lemma split_degree (H : E → Finset V) (v : V) {R : Finset E} (h : R ⊆ F) :
    degree H (F \ R) v + degree H R v = degree H F v := by
  unfold degree
  have d : Disjoint (F \ R) R := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  rw [← card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union,sdiff_union_of_subset h]

/-- Against any strategy, attack at `v` while possible. -/
lemma attack {H : E → Finset V} {s : ℝ}
    (h : Keeps (fun F _ B => F = ∅ → ∀ v, s ≤ taken H B v) F M B) (v : V) :
    ∃ n : ℕ, s ≤ (n:ℝ) ∧ 2*n ≤ degree H F v + 2 * degree H B v := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    cases h with
    | intro now R legal later =>
      rcases F.eq_empty_or_nonempty with rfl|ne
      · exact ⟨degree H B v,now rfl v,Nat.le_add_left ..⟩
      have pick : ∃ e ∈ F, ∀ f ∈ F, v ∈ H f → v ∈ H e := by
        by_cases k : ∃ e ∈ F, v ∈ H e
        · obtain ⟨e,he,hv⟩ := k
          exact ⟨e,he,fun _ _ _ => hv⟩
        obtain ⟨e,he⟩ := ne
        exact ⟨e,he,fun f hf hv => False.elim (k ⟨f,hf,hv⟩)⟩
      obtain ⟨e,he,hv⟩ := pick
      have small : F.erase e \ R e ⊂ F := ⟨sdiff_subset.trans (erase_subset _ _),
        fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩
      obtain ⟨n,ns,le⟩ := ih _ small (later e he)
      have aux : R e ⊆ F.erase e ∧ degree H (R e) v ≤ degree H {e} v := by
        rcases legal e he with ⟨_,h⟩|⟨f,hf,h⟩
        · simp [h,degree]
        rw [h]
        refine ⟨singleton_subset_iff.mpr hf,?_⟩
        by_cases k : v ∈ H f
        · simp [degree,filter_singleton,k,hv f (mem_of_mem_erase hf) k]
        simp [degree,filter_singleton,k]
      have f := split_degree H v aux.1
      have g := split_degree H v (singleton_subset_iff.mpr he)
      rw [sdiff_singleton_eq_erase] at g
      have u : degree H (B ∪ R e) v ≤ degree H B v + degree H (R e) v := by
        unfold degree
        rw [filter_union]
        exact card_union_le _ _
      exact ⟨n,ns,by omega⟩

lemma score_upper {H : E → Finset V} {s : ℝ} {d : ℕ}
    (h : Keeps (fun F _ B => F = ∅ → ∀ v, s ≤ taken H B v) X ∅ ∅) {v : V}
    (eq : degree H X v = d) : s ≤ (d:ℝ)/2 := by
  obtain ⟨k,hk,le⟩ := attack h v
  rw [show degree H ∅ v = 0 by simp [degree],eq] at le
  have : (2:ℝ) * k ≤ d := by exact_mod_cast (by omega : 2 * k ≤ d)
  linarith

/-! ### Regular boards -/

/-- Breaker can finish with at least `n` labels at every vertex. -/
def Score (H : E → Finset V) (X : Finset E) (n : ℕ) : Prop :=
  Keeps (fun F _ B => F = ∅ → ∀ v, n ≤ degree H B v) X ∅ ∅

/-- Maker can finish with at least `n` labels at some vertex. -/
def Reach (H : E → Finset V) (X : Finset E) (n : ℕ) : Prop :=
  Forces (fun M _ => ∃ v, n ≤ degree H M v) X ∅ ∅

lemma Position.split {H : E → Finset V} (h : Position X ∅ M B) (v : V) :
    degree H M v + degree H B v = degree H X v := by
  have := h.sum H v
  unfold taken at this
  exact_mod_cast this

/-- If the goal holds at the end of every play, any moves will do. -/
lemma Forces.of_all {P : Finset E → Finset E → Prop} (goal : ∀ M B, Position X ∅ M B → P M B)
    (h : Position X F M B) : Forces P F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · exact .done (goal _ _ h)
    refine .play e he fun R hr => ih _ ?_ (h.next he hr)
    exact ⟨sdiff_subset.trans (erase_subset _ _),fun s => notMem_erase e F (mem_sdiff.mp (s he)).1⟩

/-- On a regular board Maker can reach `m` at some vertex exactly if Breaker cannot secure more
than `d - m` everywhere. So the best results of the two players add up to `d`. -/
theorem regular_value [Nonempty V] {H : E → Finset V} {d : ℕ} (reg : ∀ v, degree H X v = d) :
    ∃ m b : ℕ, IsGreatest {n | Reach H X n} m ∧ IsGreatest {n | Score H X n} b ∧ m + b = d := by
  have zero : (0:ℕ) ∈ {n | Reach H X n} :=
    Forces.of_all (fun _ _ _ => ⟨Classical.arbitrary V,Nat.zero_le _⟩) (begin_play X)
  have top (n : ℕ) (hn : n ∈ {n | Reach H X n}) : n ≤ d := by
    obtain ⟨A,D,⟨v,hv⟩,pos⟩ := Forces.meet hn
      (any_play (X:=X) (C:=fun F M B => Position X F M B) fun p => p)
    have := pos.split (H:=H) v
    have := reg v
    omega
  have bd : BddAbove {n | Reach H X n} := ⟨d,top⟩
  obtain ⟨m,hm⟩ : ∃ m, IsGreatest {n | Reach H X n} m :=
    ⟨_,Nat.sSup_mem ⟨_,zero⟩ bd,fun n hn => le_csSup bd hn⟩
  have md := top m hm.1
  refine ⟨m,d-m,hm,⟨?_,?_⟩,by omega⟩
  · have no : ¬ Reach H X (m+1) := fun h => by have := hm.2 h; omega
    have keep := ((determined _ X ∅ ∅).resolve_left no).position (begin_play X)
    refine keep.weaken fun F M B k z v => ?_
    obtain ⟨k,pos⟩ := k
    subst z
    have a : ¬ m+1 ≤ degree H M v := fun h => k rfl ⟨v,h⟩
    have := pos.split (H:=H) v
    have := reg v
    omega
  intro n hn
  obtain ⟨A,D,⟨v,hv⟩,low,pos⟩ := Forces.meet hm.1 (Keeps.position hn (begin_play X))
  have := low rfl v
  have := pos.split (H:=H) v
  have := reg v
  omega

end
end Half
