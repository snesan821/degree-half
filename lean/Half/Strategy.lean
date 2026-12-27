import Half.Reply
namespace Half
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {X : Finset (Sym2 V)}
  {d : ℕ} {w ε K : ℝ} {A J : Fund V} {R : Region V}

theorem strategy (board : Board d X) (a : Budget X w ε K A)
    (pay : Payments X ε A J) (acc : Accuracy X ε J R) (volt : Voltage X ε R) :
    Holds w X ∅ ∅ := by
  apply tree (fun F M B => F ⊆ X ∧ M ⊆ X ∧ B ⊆ X ∧ Inv A w F M B)
  · refine ⟨Subset.rfl, empty_subset _, empty_subset _, fun p hp => ?_⟩
    simpa [bill] using sub_nonpos.mpr (a.initial p hp)
  · rintro F M B ⟨s,sm,sb,i⟩ v
    apply sub_nonpos.mp
    refine separate (x:=fun j => taken M j - taken B j - w) (fun p hp => ?_) v
    have k := i p hp
    rw [bill, incidence_sum (board.sub sm), incidence_sum (board.sub sb)] at k
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    linarith [a.nn F s p hp]
  rintro F M B sub fm fb ⟨_,sm,sb,i⟩ e he
  obtain ⟨D,hr,h⟩ := a.respond pay acc volt sub i he
  have sd : D ⊆ F.erase e := by
    rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · exact empty_subset _
    · exact singleton_subset_iff.mpr hf
  have le := (erase_subset e F).trans sub
  refine ⟨D,hr,sdiff_subset.trans le,insert_subset (sub he) sm,union_subset sb (sd.trans le),
    fun p hp => ?_⟩
  have mono : A (F.erase e \ D) p ≤ A (F.erase e) p := by
    rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · simp
    rw [sdiff_singleton_eq_erase]
    exact a.mono le hf hp
  have k := h p hp
  unfold need bill at k
  rw [bill, sum_insert (disjoint_left.mp fm he),
    sum_union (fb.symm.mono_right (sd.trans (erase_subset _ _)))]
  linarith

/-- Remaining inputs to the strategy. No restriction is imposed on graph order. -/
def LargeBoards : Prop :=
  ∀ d : ℕ, 2 ≤ d → bound d < d → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (X : Finset (Sym2 V)), Board d X →
    ∃ (ε K : ℝ) (A J : Fund V) (R : Region V), Budget X (bound d) ε K A ∧
      Payments X ε A J ∧ Accuracy X ε J R ∧ Voltage X ε R

theorem conditional_strategy (large : LargeBoards) : Target := by
  intro d hd V _ _ G _ deg
  have board := graph_board G deg
  rcases le_or_gt (d : ℝ) (bound d) with hw|hw
  · exact easy board hw
  obtain ⟨_,_,_,_,_,a,pay,acc,volt⟩ := large d hd hw V _ board
  exact strategy board a pay acc volt

end Half
