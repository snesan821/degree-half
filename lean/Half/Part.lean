import Half.Attain
import Half.Shell

namespace Half
open Finset Par
noncomputable section
variable {V : Type} [DecidableEq V] {d m : ℕ} {F Y : Finset (Sym2 V)} {C : Finset V}
  {p x : V → ℝ} {s : Ratios V}

omit [DecidableEq V] in
lemma peak_sub (sub : Y ⊆ F) (x : V → ℝ) : peak Y x ≤ peak F x :=
  peak_le (peak_spec _ _).1 fun e he => (peak_spec _ _).2 e (sub he)

omit [DecidableEq V] in
lemma peak_empty (x : V → ℝ) : peak ∅ x = 0 :=
  le_antisymm (peak_le le_rfl (by simp)) (peak_spec _ _).1

namespace Rows
variable (U : Rows V d)

lemma block_nn (hd : 47 ≤ Real.log d) (hp : Pos p) (ok : Feasible d C p s x) :
    0 ≤ U.block F C p m s x :=
  add_nonneg (mul_nonneg (fee_nn hd _ _) (sum_nonneg fun j _ => (hp j).le))
    (add_nonneg (add_nonneg (U.rates_nn hd hp ok.1)
      (sum_nonneg fun _ hj => terminal_nn hd hp ok hj)) (peak_spec _ _).1)

lemma block_sub (sub : Y ⊆ F) : U.block Y C p m s x ≤ U.block F C p m s x := by
  have h : internal Y C ⊆ internal F C := fun e he =>
    mem_internal.mpr ⟨sub (mem_internal.mp he).1,(mem_internal.mp he).2⟩
  exact add_le_add_right (add_le_add_right (peak_sub h _) _) _

lemma block_empty (F : Finset (Sym2 V)) (p : V → ℝ) (m : ℕ) (s : Ratios V) (x : V → ℝ) :
    U.block F ∅ p m s x = 0 := by
  have e : internal F ∅ = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e
    induction e using Sym2.inductionOn
    simp [inside_mk]
  simp [block,charge,terms,rates,top,e,peak_empty]

variable [Fintype V]

def allowed (d : ℕ) (C : Finset V) (m : ℕ) :=
  m ≤ Fintype.card V ∧ C.card ≤ D d (m+1)

omit [DecidableEq V] in
lemma deepest (hd : 47 ≤ Real.log d) (C : Finset V) : allowed d C (Fintype.card V) := by
  let i := Fintype.card V + 1
  have hi : 1 ≤ i := Nat.succ_pos _
  have h : (i:ℝ) + 1 ≤ D d i := by
    have k := (r_index hd hi).trans (A_low hd i)
    have v := Real.add_one_le_exp (A d i)
    rw [← D_eq] at v
    linarith
  have hn : i + 1 ≤ D d i := by exact_mod_cast h
  exact ⟨le_rfl,(card_le_univ C).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans hn))⟩

def costs (F : Finset (Sym2 V)) (p : V → ℝ) (C : Finset V) : Set ℝ :=
  {z | ∃ m s x, allowed d C m ∧ Feasible d C p s x ∧ z = U.block F C p m s x}

def part (F : Finset (Sym2 V)) (p : V → ℝ) (C : Finset V) := sInf (U.costs F p C)

lemma part_le (hd : 47 ≤ Real.log d) (hp : Pos p)
    (al : allowed d C m) (ok : Feasible d C p s x) :
    U.part F p C ≤ U.block F C p m s x := by
  apply csInf_le _ (show U.block F C p m s x ∈ U.costs F p C from ⟨m,s,x,al,ok,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨_,_,_,_,ok,rfl⟩
  exact U.block_nn hd hp ok

theorem part_min (hd : 47 ≤ Real.log d) (hp : Pos p) (F : Finset (Sym2 V)) (C : Finset V) :
    ∃ m s x, allowed d C m ∧ (s,x) ∈ U.box C p ∧ U.part F p C = U.block F C p m s x := by
  classical
  choose r y box lo using U.attain hp F C
  let I := (Iic (Fintype.card V)).filter (allowed d C)
  have mem (j : ℕ) : j ∈ I ↔ allowed d C j := by
    simp [I,allowed]
  obtain ⟨m,hm,h⟩ := exists_min_image I (fun j => U.block F C p j (r j) (y j))
    ⟨_,(mem _).mpr (deepest hd C)⟩
  have al := (mem _).mp hm
  have ok := U.feasible hp (box m)
  refine ⟨m,r m,y m,al,box m,le_antisymm (U.part_le hd hp al ok) ?_⟩
  apply le_csInf (show (U.costs F p C).Nonempty from ⟨_,m,r m,y m,al,ok,rfl⟩)
  rintro _ ⟨j,t,z,hj,hz,rfl⟩
  exact (h j ((mem j).mpr hj)).trans (lo j t z hz)

lemma part_sub (hd : 47 ≤ Real.log d) (hp : Pos p) (sub : Y ⊆ F) (C : Finset V) :
    U.part Y p C ≤ U.part F p C := by
  obtain ⟨m,s,x,al,h,eq⟩ := U.part_min hd hp F C
  rw [eq]
  exact (U.part_le hd hp al (U.feasible hp h)).trans (U.block_sub sub)

lemma part_nn (hd : 47 ≤ Real.log d) (hp : Pos p) (F : Finset (Sym2 V)) (C : Finset V) :
    0 ≤ U.part F p C := by
  obtain ⟨m,s,x,_,h,eq⟩ := U.part_min hd hp F C
  rw [eq]
  exact U.block_nn hd hp (U.feasible hp h)

lemma part_empty (hd : 47 ≤ Real.log d) (hp : Pos p) (F : Finset (Sym2 V)) :
    U.part F p ∅ = 0 := by
  obtain ⟨_,_,_,_,_,eq⟩ := U.part_min hd hp F ∅
  exact eq.trans (U.block_empty ..)

end Rows
end
end Half
