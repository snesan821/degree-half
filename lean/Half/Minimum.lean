import Half.Regular

namespace Half
open Finset
noncomputable section
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {f : Sym2 V → Sym2 W} {F M B : Finset (Sym2 V)} {Q : Goal W}

omit [DecidableEq V] in
lemma Reply.pull {R : Finset (Sym2 W)} (h : Reply (F.image f) R) :
    ∃ D, Reply F D ∧ D.image f = R := by
  rcases h with ⟨h,rfl⟩|⟨e,he,rfl⟩
  · exact ⟨∅,.inl ⟨by simpa using h,rfl⟩,image_empty f⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp he
  exact ⟨{j},.inr ⟨j,hj,rfl⟩,image_singleton f j⟩

lemma Defends.reply (h : Defends Q (F.image f) (M.image f) (B.image f))
    (inj : Function.Injective f) (e : Sym2 V) (he : e ∈ F) :
    ∃ R, Reply (F.erase e) R ∧
      Defends Q (((F.erase e) \ R).image f) ((insert e M).image f) ((B ∪ R).image f) := by
  have move {Y A D : Finset (Sym2 W)} (w : Defends Q Y A D) (k : f e ∈ Y) :
      ∃ R, Reply (Y.erase (f e)) R ∧ Defends Q ((Y.erase (f e)) \ R) (insert (f e) A) (D ∪ R) := by
    cases w with
    | done => simp at k
    | play _ R legal all => exact ⟨_,legal _ k,all _ k⟩
  obtain ⟨R,hr,w⟩ := move h (mem_image_of_mem f he)
  rw [← image_erase inj] at hr
  obtain ⟨D,hd,eq⟩ := hr.pull
  refine ⟨D,hd,?_⟩
  rwa [image_sdiff _ _ inj,image_erase inj,image_insert,image_union,eq]

lemma Defends.pull (inj : Function.Injective f) {P : Goal V}
    (goal : ∀ M B, Q (M.image f) (B.image f) → P M B)
    (h : Defends Q (F.image f) (M.image f) (B.image f)) : Defends P F M B := by
  induction F using Finset.strongInductionOn generalizing M B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|ne
    · rw [image_empty] at h
      cases h with
      | done q => exact .done (goal M B q)
      | play ne => simp at ne
    choose! R legal cont using h.reply inj
    apply Defends.play ne R legal
    intro e he
    exact ih _ ⟨sdiff_subset.trans (erase_subset _ _),
      fun sub => notMem_erase e F (mem_sdiff.mp (sub he)).1⟩ (cont e he)

abbrev Copy (V : Type) := V × Option (Sym2 V)

/-- The first copy receives the selected incidences. Every other incidence
    gets its own copy, labelled by the original edge. -/
def liftEdge (S : V → Finset (Sym2 V)) (e : Sym2 V) : Sym2 (Copy V) :=
  e.map fun v => (v,if e ∈ S v then none else some e)

variable (S : V → Finset (Sym2 V))

lemma lift_inj : Function.Injective (liftEdge S) := by
  have h : Function.LeftInverse (Sym2.map Prod.fst) (liftEdge S) := by
    intro e
    induction e using Sym2.inductionOn
    rfl
  exact h.injective

lemma first_copy (v : V) (e : Sym2 V) : (v,none) ∈ liftEdge S e ↔ v ∈ e ∧ e ∈ S v := by
  simp [liftEdge,Sym2.mem_map]

lemma lesser_copy {v : V} {e g : Sym2 V} (h : (v,some g) ∈ liftEdge S e) : e = g := by
  simp [liftEdge,Sym2.mem_map] at h
  exact h.2.2

variable {d : ℕ} {X : Finset (Sym2 V)}

lemma selected (inc : ∀ v, S v ⊆ X.filter (fun e => v ∈ e)) (v : V) :
    ((X.image (liftEdge S)).filter (fun e => (v,none) ∈ e)).card = (S v).card := by
  rw [filter_image,card_image_of_injective _ (lift_inj S)]
  congr 1
  ext e
  rw [mem_filter,first_copy]
  exact ⟨fun h => h.2.2,fun h => ⟨(mem_filter.mp (inc v h)).1,(mem_filter.mp (inc v h)).2,h⟩⟩

lemma split_board (hd : 2 ≤ d) (simple : ∀ e ∈ X, ¬ e.IsDiag)
    (inc : ∀ v, S v ⊆ X.filter (fun e => v ∈ e)) (size : ∀ v, (S v).card = d) :
    Board d (X.image (liftEdge S)) := by
  constructor
  · intro e he
    obtain ⟨g,hg,rfl⟩ := mem_image.mp he
    apply mt _ (simple _ hg)
    induction g using Sym2.inductionOn with
    | _ i j =>
      rw [liftEdge,Sym2.map_mk,Sym2.mk_isDiag_iff,Sym2.mk_isDiag_iff]
      exact fun h => congrArg Prod.fst h
  rintro ⟨v,_|e⟩
  · rw [selected S inc,size]
  rw [filter_image,card_image_of_injective _ (lift_inj S)]
  apply le_trans _ (show 1 ≤ d by omega)
  exact card_le_one.mpr fun _ h _ k =>
    (lesser_copy S (mem_filter.mp h).2).trans (lesser_copy S (mem_filter.mp k).2).symm

lemma taken_first (B : Finset (Sym2 V)) (v : V) : taken (B.image (liftEdge S)) (v,none) ≤ taken B v := by
  unfold taken
  rw [filter_image,card_image_of_injective _ (lift_inj S)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,((first_copy S v e).mp (mem_filter.mp h).2).1⟩

variable [Fintype V]

lemma on_board (hd : 2 ≤ d) (b : Board d X) : Holds (bound d) X ∅ ∅ := by
  rcases le_or_gt (d:ℝ) (bound d) with h|h
  · exact easy b h
  obtain ⟨_,_,_,_,_,a,pay,acc,volt⟩ := large_boards d hd h V _ b
  exact strategy b a pay acc volt

theorem minimum_degree (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, d ≤ G.degree v) :
    Defends (fun _ B => ∀ v, (d:ℝ)/2 - errorTerm d ≤ taken B v) G.edgeFinset ∅ ∅ := by
  have chooseS (v : V) : ∃ A ⊆ G.edgeFinset.filter (fun e => v ∈ e), A.card = d := by
    apply exists_subset_card_eq
    rw [← G.incidenceFinset_eq_filter,G.card_incidenceFinset_eq_degree]
    exact h v
  choose S sub size using chooseS
  have b := split_board S hd (fun e he => G.not_isDiag_of_mem_edgeFinset he) sub size
  let Q : Goal (Copy V) := fun _ B => ∀ v, (d:ℝ)/2 - errorTerm d ≤ taken B (v,none)
  have play : Defends Q (G.edgeFinset.image (liftEdge S)) ∅ ∅ := by
    apply (on_board hd b).defend _ (begin_play _)
    intro A B pos safe v
    have deg : taken (G.edgeFinset.image (liftEdge S)) (v,none) = d := by
      rw [taken,selected S sub,size]
    linarith [pos.sum (v,none),deg,safe (v,none),bound_twice d]
  apply Defends.pull (Q:=Q) (lift_inj S) (fun _ B ok v => (ok v).trans (taken_first S B v))
  simpa using play

end
end Half
