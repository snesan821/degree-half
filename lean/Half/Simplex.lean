import Half.Shearer

/-! The region of good vectors along a clique. The claim in the proof of Lemma 6 of the paper. -/

namespace Half.Root.Dep
open Finset Real
noncomputable section
variable {V : Type} [DecidableEq V] (D : Dep V)
  {A B C S T : Finset V} {z w : V → ℝ}

lemma Q_linear (cl : D.Clique B) (s : B ⊆ S) (z : V → ℝ) :
    D.Q S z = D.Q (S \ B) z - ∑ i ∈ B, z i * D.Q (S \ D.N i) z := by
  induction B using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i B hi ih =>
    have is := insert_subset_iff.mp s
    have bs : B ⊆ S.erase i := fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction,is.2 ha⟩
    have c : D.Clique B := fun a ha => (subset_insert _ _).trans (cl a (mem_insert_of_mem ha))
    rw [D.Q_rec is.1,ih c bs,sum_insert hi,show S.erase i \ B = S \ insert i B by
      ext; simp; tauto]
    have eq (a : V) (ha : a ∈ B) : S.erase i \ D.N a = S \ D.N a := by
      have n : i ∈ D.N a := cl a (mem_insert_of_mem ha) (mem_insert_self ..)
      ext
      simp
      grind
    simp_rw [sum_congr (s₁:=B) (s₂:=B) (f:=fun a => z a * D.Q (S.erase i \ D.N a) z)
      (g:=fun a => z a * D.Q (S \ D.N a) z) rfl (by intro a ha; rw [eq a ha])]
    ring

def Separated (C A : Finset V) :=
  ∀ i ∈ A, ∀ j ∈ C, j ∈ D.N i → j ∈ A

lemma factor (sep : D.Separated C A) (s : S ⊆ C) (z : V → ℝ) :
    D.Q S z = D.Q (S ∩ A) z * D.Q (S \ A) z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases (S ∩ A).eq_empty_or_nonempty with h|⟨i,hi⟩
    · rw [h,Q_empty,one_mul,sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr h)]
    have ⟨si,ai⟩ := mem_inter.mp hi
    have sub : S \ D.N i ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e si)).2 (D.self i)⟩
    rw [D.Q_rec si,ih _ (erase_ssubset si) ((erase_subset ..).trans s),ih _ sub (sdiff_subset.trans s),
      D.Q_rec hi,show S.erase i ∩ A = (S ∩ A).erase i by ext; simp,
      show S.erase i \ A = S \ A by ext; simp; grind,
      show (S \ D.N i) ∩ A = (S ∩ A) \ D.N i by ext; simp; tauto,
      show (S \ D.N i) \ A = S \ A by
        ext j
        simp only [mem_sdiff]
        have := fun hj => sep i ai j (s hj)
        tauto]
    ring

def Connected (C : Finset V) := ∀ A ⊂ C, A.Nonempty → ¬ D.Separated C A

lemma strict (con : D.Connected C) (g : D.Good C z) (h : Pos z) (s : S ⊂ C) :
    0 < D.Q S z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    have n := con S s ne
    unfold Separated at n
    push Not at n
    obtain ⟨i,hi,j,hj,a,nj⟩ := n
    have sub : S \ D.N j ⊂ S := ⟨sdiff_subset,fun e => (mem_sdiff.mp (e hi)).2 (D.rev _ _ a)⟩
    have k := g (insert j S) (insert_subset hj s.1)
    rw [D.Q_rec (mem_insert_self ..),erase_insert nj,
      show insert j S \ D.N j = S \ D.N j by ext; simp; have := D.self j; grind] at k
    exact lt_of_lt_of_le (mul_pos (h j) (ih _ sub (lt_trans sub s))) (sub_nonneg.mp k)

def Change (C B : Finset V) (z w : V → ℝ) := ∀ j ∈ C, j ∉ B → z j = w j

lemma Q_change (cl : D.Clique B) (s : S ⊆ C) (ch : Change C B z w) :
    D.Q S w = D.Q (S \ B) z - ∑ i ∈ S ∩ B, w i * D.Q (S \ D.N i) z := by
  have c : D.Clique (S ∩ B) := fun i hi => inter_subset_right.trans (cl i (mem_inter.mp hi).2)
  rw [D.Q_linear c inter_subset_left,show S \ (S ∩ B) = S \ B by ext; simp]
  congr 1
  · exact D.Q_congr fun i hi => (ch i (s (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2).symm
  · refine sum_congr rfl fun i hi => congrArg (w i * ·) (D.Q_congr ?_)
    exact fun j hj => (ch j (s (mem_sdiff.mp hj).1) fun h =>
      (mem_sdiff.mp hj).2 (cl i (mem_inter.mp hi).2 h)).symm

lemma reach (con : D.Connected C) (cl : D.Clique B) (g : D.Good C z) (h : Pos z)
    (ch : Change C B z w) (hw : Pos w) (ok : 0 ≤ D.Q C w) : D.Good C w := by
  classical
  by_contra bad
  unfold Good at bad
  push Not at bad
  obtain ⟨T,ts,tn⟩ := bad
  let I := C.powerset.filter (fun A => D.Q A w < 0)
  let r := fun A => D.Q A z / (D.Q A z - D.Q A w)
  have info (A) (ha : A ∈ I) : A ⊂ C ∧ 0 < D.Q A z ∧ D.Q A w < 0 := by
    obtain ⟨a,b⟩ := mem_filter.mp ha
    have ss := (mem_powerset.mp a).ssubset_of_ne (by rintro rfl; linarith)
    exact ⟨ss,D.strict con g h ss,b⟩
  obtain ⟨A,ha,lo⟩ := I.exists_min_image r ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ts,tn⟩⟩
  obtain ⟨ss,a,b⟩ := info A ha
  let t := r A
  have ht : 0 < t := div_pos a (by linarith)
  have lt : t < 1 := (div_lt_one (by linarith : 0 < D.Q A z - D.Q A w)).mpr (by linarith)
  let u := fun i => (1-t)*z i + t*w i
  have hu : Pos u := fun i => add_pos (mul_pos (sub_pos.mpr lt) (h i)) (mul_pos ht (hw i))
  have eq (Y : Finset V) (s : Y ⊆ C) : D.Q Y u = D.Q Y z - t*(D.Q Y z - D.Q Y w) := by
    have ch' : Change C B z u := by intro j hj n; unfold u; rw [ch j hj n]; ring
    rw [D.Q_change cl s ch',D.Q_change cl s ch,
        D.Q_change cl s (show Change C B z z from fun _ _ _ => rfl)]
    simp only [u,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    ring
  have gu : D.Good C u := by
    intro Y s
    rw [eq _ s]
    by_cases n : D.Q Y w < 0
    · have l : t ≤ r Y := lo Y (mem_filter.mpr ⟨mem_powerset.mpr s,n⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ (by linarith [g _ s] : 0 < D.Q Y z - D.Q Y w)).mp l)
    push Not at n
    nlinarith [g _ s]
  have k := D.strict con gu hu ss
  rw [eq A ss.1,show t*(D.Q A z - D.Q A w) = D.Q A z from div_mul_cancel₀ _ (by linarith)] at k
  linarith

lemma simplex (cl : D.Clique B) (ne : B.Nonempty) (s : B ⊆ C)
    (g : D.Good C z) (h : Pos z) :
    ∃ (a : V → ℝ) (K : ℝ), 0 < K ∧ (∀ i ∈ B, 0 < a i) ∧
      ∀ w, Pos w → Change C B z w → (D.Good C w ↔ ∑ i ∈ B, w i * a i ≤ K) := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases con : D.Connected C
    · refine ⟨fun i => D.Q (C \ D.N i) z, D.Q (C \ B) z, D.strict con g h (sdiff_ssubset s ne),
        fun i hi => D.strict con g h ⟨sdiff_subset,fun e =>
          (mem_sdiff.mp (e (s hi))).2 (D.self i)⟩,?_⟩
      intro w hw ch
      have eq := D.Q_change cl (show C ⊆ C from Subset.rfl) ch
      rw [inter_eq_right.mpr s] at eq
      rw [← sub_nonneg,← eq]
      exact ⟨fun gw => gw _ Subset.rfl, D.reach con cl g h ch hw⟩
    unfold Connected at con
    push Not at con
    obtain ⟨A,sa,na,sep⟩ := con
    have exists_piece : ∃ U ⊂ C, B ⊆ U ∧ D.Separated C U := by
      rcases (B ∩ A).eq_empty_or_nonempty with dis|⟨i,hi⟩
      · refine ⟨C \ A,sdiff_ssubset sa.1 na,fun i hi => mem_sdiff.mpr ⟨s hi,fun ha => ?_⟩,?_⟩
        · exact notMem_empty i (dis ▸ (mem_inter.mpr ⟨hi,ha⟩ : i ∈ B ∩ A))
        intro i hi j hj hj'
        exact mem_sdiff.mpr ⟨hj,fun ha => (mem_sdiff.mp hi).2
          (sep j ha i (mem_sdiff.mp hi).1 (D.rev _ _ hj'))⟩
      · exact ⟨A,sa,fun j hj => sep i (mem_inter.mp hi).2 j (s hj) (cl i (mem_inter.mp hi).1 hj),sep⟩
    obtain ⟨U,sc,su,hs⟩ := exists_piece
    obtain ⟨a,K,k,ap,r⟩ := ih U sc su (fun S sub => g _ (sub.trans sc.1))
    refine ⟨a,K,k,ap,fun w hw ch => ?_⟩
    rw [← r w hw (fun j hj => ch j (sc.1 hj))]
    refine ⟨fun gw S sub => gw S (sub.trans sc.1),?_⟩
    intro gu S sub
    rw [D.factor hs sub,D.Q_congr (S:=S \ U) (z:=w) (w:=z) (by
      intro i hi
      exact (ch i (sub (mem_sdiff.mp hi).1) fun hb => (mem_sdiff.mp hi).2 (su hb)).symm)]
    exact mul_nonneg (gu _ inter_subset_right) (g _ (sdiff_subset.trans sub))

end
end Half.Root.Dep
