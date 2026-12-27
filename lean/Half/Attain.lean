import Half.Cuts

namespace Half
open Finset Par
noncomputable section

lemma cont_sum {α ι : Type} [TopologicalSpace α] {x : α} (S : Finset ι)
    (f : α → ι → ℝ) (h : ∀ i ∈ S, ContinuousAt (fun a => f a i) x) :
    ContinuousAt (fun a => ∑ i ∈ S, f a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact continuousAt_const
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

variable {V : Type} {d m : ℕ} {F : Finset (Sym2 V)} {C : Finset V} {p : V → ℝ}

lemma peak_insert (e : Sym2 V) (F : Finset (Sym2 V)) (x : V → ℝ) [DecidableEq V] :
    peak (insert e F) x = max (pe x e) (peak F x) := by
  have a := peak_spec F x
  have b := peak_spec (insert e F) x
  apply le_antisymm
  · apply peak_le (le_max_of_le_right a.1)
    intro f hf
    rcases mem_insert.mp hf with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (a.2 f h)
  exact max_le (b.2 e (mem_insert_self _ _))
    (peak_le b.1 fun f hf => b.2 f (mem_insert_of_mem hf))

lemma peak_cont {α : Type} [TopologicalSpace α] {x : α} (F : Finset (Sym2 V))
    (f : α → V → ℝ) (h : ∀ j, ContinuousAt (fun a => f a j) x) :
    ContinuousAt (fun a => peak F (f a)) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have z (a : α) : peak ∅ (f a) = 0 := le_antisymm (peak_le le_rfl (by simp)) (peak_spec _ _).1
    simp only [z]; exact continuousAt_const
  | @insert e F _ ih =>
    simp only [peak_insert]
    refine ContinuousAt.sup ?_ ih
    induction e using Sym2.inductionOn with
    | _ i j => exact (h i).add (h j)

namespace Rows
variable [DecidableEq V] (U : Rows V d)

abbrev Controls (V : Type) := Ratios V × (V → ℝ)

lemma forecast_cont {q : Controls V} (ok : Valid d q.1) (m : ℕ) (y : Controls V → V → ℝ)
    (hy : ∀ j, ContinuousAt (fun z => y z j) q) (j : V) :
    ContinuousAt (fun z => U.forecast C z.1 m (y z) j) q := by
  induction m generalizing y with
  | zero => exact hy j
  | succ m ih =>
    simp only [forecast]
    apply ih (fun z => U.step C z.1 (m+1) (y z))
    intro v
    refine ContinuousAt.div (cont_sum _ y (fun k _ => hy k)) ?_ (ok.pos (by omega) v).ne'
    fun_prop

lemma block_cont (hp : Pos p) (m : ℕ) :
    ContinuousOn (fun q : Controls V => U.block F C p m q.1 q.2) (U.box C p) := by
  intro q hq
  have ok := U.feasible hp hq
  apply ContinuousAt.continuousWithinAt
  unfold block charge top rates terms
  refine continuousAt_const.add ((ContinuousAt.add ?_ ?_).add
    (peak_cont _ _ (U.forecast_cont ok.1 _ (fun z => z.2) (fun j => by fun_prop))))
  · apply cont_sum
    intro i hi
    apply cont_sum
    intro j _
    have pos := ok.1.pos (mem_Icc.mp hi).1 j
    have ct : ContinuousAt (fun z : Controls V => z.1 i j) q := by fun_prop
    exact continuousAt_const.mul ((continuousAt_const.mul
      ((ct.div_const _).log (div_pos pos (G_pos d i)).ne')).add
        (continuousAt_const.div ct pos.ne'))
  apply cont_sum
  intro j hj
  have ct : ContinuousAt (fun z : Controls V => z.2 j) q := by fun_prop
  exact continuousAt_const.mul (ct.sub (continuousAt_const.mul
    ((ct.div_const _).log (div_pos (ok.2 j hj).1 (hp.total ⟨j,hj⟩)).ne')))

/-- The projected box is compact in the product topology, including unused
    coordinates. Projection lets us compare against unrestricted controls. -/
theorem attain (hp : Pos p) (F : Finset (Sym2 V)) (C : Finset V) (m : ℕ) :
    ∃ s x, (s,x) ∈ U.box C p ∧ ∀ t y, Feasible d C p t y →
      U.block F C p m s x ≤ U.block F C p m t y := by
  have ne : (U.box C p).Nonempty := ⟨_,U.projected hp (fun _ => p) p⟩
  have comp : IsCompact (U.box C p) := isCompact_Icc
  obtain ⟨⟨s,x⟩,h,lo⟩ := comp.exists_isMinOn ne (U.block_cont (F:=F) hp m)
  refine ⟨s,x,h,fun t y ok => ?_⟩
  apply (lo (U.projected hp t y)).trans
  exact add_le_add_right (U.projection hp ok m).le _

end Rows
end
end Half
