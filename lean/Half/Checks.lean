import Half.Minimum

open Half Finset

/-- Re-state the full target independently of the bound abbreviation. -/
example (d : ℕ) (hd : 2 ≤ d) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ∀ v, G.degree v ≤ d) :
    Holds (2800 * (d:ℝ)^((3:ℝ)/4) * Real.log d) G.edgeFinset ∅ ∅ :=
  one_half d hd V G h

namespace GameChecks

abbrev Edge := Sym2 (Fin 3)
abbrev ab : Edge := s(0,1)
abbrev bc : Edge := s(1,2)
abbrev ac : Edge := s(0,2)

lemma last {M B : Finset Edge} {e : Edge} {w : ℝ} (h : Holds w {e} M B) :
    Safe w (insert e M) B := by
  have step {F : Finset Edge} (k : Holds w F M B) (he : e ∈ F) :
      ∃ D, Reply (F.erase e) D ∧ Holds w ((F.erase e) \ D) (insert e M) (B ∪ D) := by
    cases k with
    | done => simp at he
    | play _ _ R legal again => exact ⟨_,legal e he,again e he⟩
  obtain ⟨D,hD,k⟩ := step h (mem_singleton_self _)
  have : D = ∅ := by simpa [Reply] using hD
  simp only [this,union_empty,erase_singleton,sdiff_empty] at k
  cases k with
  | done ok => exact ok
  | play ne => simp at ne

example : ¬ Holds 0 {ab} ∅ ∅ := by
  intro h
  have k := last h 0
  norm_num [taken,ab,Sym2.mem_iff] at k

example : Reply (({ab,bc,ac} : Finset Edge).erase ab) {bc} :=
  Or.inr ⟨bc,by decide,rfl⟩

example : (({ab,bc,ac} : Finset Edge).erase ab) \ {bc} = {ac} := by decide

example : Safe 1 {ab} {bc} := by
  intro j
  fin_cases j <;> norm_num [taken,filter_singleton,ab,bc,Sym2.mem_iff]

example : ¬ Holds 1 {ac} {ab} {bc} := by
  intro h
  have k := last h 0
  have m : taken {ac,ab} 0 = 2 := by
    unfold taken
    exact_mod_cast (by decide : (({ac,ab} : Finset Edge).filter (fun e => (0:Fin 3) ∈ e)).card = 2)
  rw [m] at k
  norm_num [taken,filter_singleton,bc,Sym2.mem_iff] at k

end GameChecks

