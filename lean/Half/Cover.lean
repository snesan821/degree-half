import Half.Toll

/-! Covers of least cost and Lemmas 8 and 9 (c) of the paper. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] {F Y : Finset E}
  {p q : V → ℝ} {e : E} {C : Finset V}
  (U : Scale) (H : E → Finset V) (X : Dep V)

def Covers (U : Scale) (H : E → Finset V) (F : Finset E) (P : Finset (Finset V)) :=
  ¬ U.simple → ∀ e ∈ F, covered P (H e)

omit [DecidableEq V] in
lemma whole (H : E → Finset V) (F : Finset E) : U.Covers H F {univ} :=
  fun _ _ _ => ⟨univ,mem_singleton_self _,subset_univ _⟩

open Classical in
def depth (F : Finset E) (p : V → ℝ) (C : Finset V) :=
  ((Iic (Fintype.card V)).filter (Allow U X C)).exists_min_image (fun m => U.block H X F C m p)
    ⟨_,mem_filter.mpr ⟨mem_Iic.mpr le_rfl,deep U X C⟩⟩ |>.choose

def part (F : Finset E) (p : V → ℝ) (C : Finset V) :=
  U.block H X F C (U.depth H X F p C) p

lemma part_min (F : Finset E) (p : V → ℝ) (C : Finset V) :
    Allow U X C (U.depth H X F p C) ∧ ∀ m, Allow U X C m → U.part H X F p C ≤ U.block H X F C m p := by
  classical
  have a := (((Iic (Fintype.card V)).filter (Allow U X C)).exists_min_image
    (fun m => U.block H X F C m p) ⟨_,mem_filter.mpr ⟨mem_Iic.mpr le_rfl,deep U X C⟩⟩).choose_spec
  exact ⟨(mem_filter.mp a.1).2,fun m h => a.2 m (mem_filter.mpr ⟨mem_Iic.mpr h.1,h⟩)⟩

lemma part_nn (hp : Pos p) (F : Finset E) (C : Finset V) :
    0 ≤ U.part H X F p C := U.block_nn H X F C _ hp
lemma part_sub (hp : Pos p) (s : Y ⊆ F) (C : Finset V) :
    U.part H X Y p C ≤ U.part H X F p C :=
  ((U.part_min H X Y p C).2 _ (U.part_min H X F p C).1).trans (U.block_sub H X s C _ hp)
lemma part_scale (hp : Pos p) {c : ℝ} (hc : 0 < c) (F : Finset E) (C : Finset V) :
    U.part H X F (c • p) C = c * U.part H X F p C := by
  apply le_antisymm
  · exact ((U.part_min H X F _ C).2 _ (U.part_min H X F p C).1).trans_eq (U.block_scale H X F C _ hp hc)
  unfold part
  rw [U.block_scale H X F C _ hp hc]
  exact mul_le_mul_of_nonneg_left ((U.part_min H X F p C).2 _ (U.part_min H X F (c • p) C).1) hc.le
lemma part_plus (hp : Pos p) (hq : Pos q) (F : Finset E) (C : Finset V) :
    U.part H X F p C + U.part H X F q C ≤ U.part H X F (p+q) C := by
  have a := (U.part_min H X F (p+q) C).1
  exact (add_le_add ((U.part_min H X F p C).2 _ a)
    ((U.part_min H X F q C).2 _ a)).trans (U.block_plus H X F C _ hp hq)

def pieces (F : Finset E) (p : V → ℝ) (P : Finset (Finset V)) :=
  ∑ C ∈ P, U.part H X F p C

def total (F : Finset E) (p : V → ℝ) (P : Finset (Finset V)) :=
  ((∑ i ∈ live H F, p i) + ∑ e ∈ F, toll P p (H e)) + U.pieces H X F p P

open Classical in
def best (F : Finset E) (p : V → ℝ) :=
  (univ.filter (U.Covers H F)).exists_min_image (U.total H X F p)
    ⟨{univ},mem_filter.mpr ⟨mem_univ _,whole U _ _⟩⟩ |>.choose

def J (F : Finset E) (p : V → ℝ) := U.total H X F p (U.best H X F p)

lemma optimal (F : Finset E) (p : V → ℝ) : U.Covers H F (U.best H X F p) ∧
    ∀ P, U.Covers H F P → U.J H X F p ≤ U.total H X F p P := by
  classical
  have k := ((univ.filter (U.Covers H F)).exists_min_image (U.total H X F p)
    ⟨{univ},mem_filter.mpr ⟨mem_univ _,whole U _ _⟩⟩).choose_spec
  exact ⟨(mem_filter.mp k.1).2,fun P h => k.2 P (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma J_nn (hp : Pos p) (F : Finset E) :
    0 ≤ U.J H X F p := add_nonneg
    (add_nonneg (sum_nonneg fun _ _ => (hp _).le) (sum_nonneg fun _ _ => toll_nn hp _ _))
    (sum_nonneg fun _ _ => U.part_nn H X hp _ _)

lemma J_scale (hp : Pos p) {c : ℝ} (hc : 0 < c) (F : Finset E) :
    U.J H X F (c • p) = c * U.J H X F p := by
  have h (P : Finset (Finset V)) : U.total H X F (c • p) P = c * U.total H X F p P := by
    simp only [total,pieces,toll_scale _ _ hc,U.part_scale H X hp hc,Pi.smul_apply,smul_eq_mul,
      ← mul_sum,mul_add]
  apply le_antisymm
  · exact ((U.optimal H X F _).2 _ (U.optimal H X F p).1).trans_eq (h _)
  unfold J
  rw [h]
  exact mul_le_mul_of_nonneg_left ((U.optimal H X F p).2 _ (U.optimal H X F (c • p)).1) hc.le

lemma J_plus (hp : Pos p) (hq : Pos q) (F : Finset E) :
    U.J H X F p + U.J H X F q ≤ U.J H X F (p+q) := by
  have k := (U.optimal H X F (p+q)).1
  apply (add_le_add ((U.optimal H X F _).2 _ k) ((U.optimal H X F _).2 _ k)).trans
  unfold J total pieces
  simp only [Pi.add_apply,sum_add_distrib]
  rw [add_add_add_comm,add_add_add_comm (∑ i ∈ live H F, p i),← sum_add_distrib,← sum_add_distrib]
  exact add_le_add (add_le_add le_rfl (sum_le_sum fun _ _ => toll_plus _ _ _ _))
    (by rw [← sum_add_distrib]; exact sum_le_sum fun _ _ => U.part_plus H X hp hq _ _)

lemma J_bound (b : Bounded U X) (hp : Pos p) (F : Finset E) :
    U.J H X F p ≤ ((1+U.limit)*U.K+2)*(∑ i, p i) := by
  apply ((U.optimal H X F p).2 _ (whole U H F)).trans
  have z (e : E) : toll {univ} p (H e) = 0 :=
    toll_zero _ ⟨univ,mem_singleton_self _,subset_univ _⟩
  simp only [total,pieces,sum_singleton,z,sum_const_zero,add_zero]
  have k : U.part H X F p univ ≤ ((1+U.limit)*U.K+1)*(∑ i, p i) :=
    block_bound (U.part_min H X F p univ).1 H F b hp
  linarith only [k,hp.sum_mono (subset_univ (live H F))]

lemma insert_part (hp : Pos p) (A : Finset V) (Q : Finset (Finset V)) :
    U.pieces H X F p (insert A Q) ≤ U.part H X F p A + U.pieces H X F p Q := by
  by_cases ha : A ∈ Q
  · rw [insert_eq_of_mem ha]
    exact le_add_of_nonneg_left (U.part_nn H X hp _ _)
  rw [pieces,pieces,sum_insert ha]

lemma replace (hc : C ∈ U.best H X F p) {T : Finset (Finset V)}
    (ok : U.Covers H F T) {a b : ℝ}
    (cost : (∑ e ∈ F, toll T p (H e)) ≤ (∑ e ∈ F, toll (U.best H X F p) p (H e)) + a)
    (parts : U.pieces H X F p T ≤ b + U.pieces H X F p ((U.best H X F p).erase C)) :
    U.part H X F p C ≤ a+b := by
  have k := (U.optimal H X F p).2 _ ok
  have s : U.pieces H X F p ((U.best H X F p).erase C) + U.part H X F p C =
      U.pieces H X F p (U.best H X F p) := sum_erase_add _ _ hc
  unfold J total at k
  linarith only [k,cost,parts,s]

lemma first_ball (hp : Pos p) (hc : C ∈ U.best H X F p) (edges : Local X H F)
    (simple : Simple H F) (mode : U.simple) (deep : 0 < U.depth H X F p C) (v : V) (hv : v ∈ C) :
    256*p v ≤ ∑ j ∈ C ∩ ball X v 1, p j := by
  let P := U.best H X F p
  let T := insert (C.erase v) (P.erase C)
  have cost : (∑ e ∈ F, toll T p (H e)) ≤ (∑ e ∈ F, toll P p (H e)) +
      ∑ j ∈ C ∩ ball X v 1, p j := by
    apply le_trans _ (add_le_add le_rfl (incident_bound edges simple hp C v T))
    classical
    unfold internal
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    have nn := toll_nn hp P (H f)
    by_cases k : H f ⊆ C ∧ v ∈ H f
    · rw [ite_eq_left k.1,ite_eq_left k.2]
      exact le_add_of_nonneg_left nn
    have le : covered P (H f) → covered T (H f) := by
      rintro ⟨A,ha,s⟩
      by_cases eq : A = C
      · subst A
        exact ⟨C.erase v,mem_insert_self ..,fun i hi => mem_erase.mpr
          ⟨by rintro rfl; exact k ⟨s,hi⟩,s hi⟩⟩
      exact ⟨A,by simp [T,eq,ha],s⟩
    apply (toll_mono hp le).trans
    exact le_add_of_nonneg_right (by split_ifs <;> first | exact le_rfl | exact toll_nn hp _ _)
  let m := U.depth H X F p C
  have up := U.replace H X hc (T:=T) (fun l => (l mode).elim) cost (U.insert_part H X hp _ _)
  have low := U.restrict H X F m hp (singleton_subset_iff.mpr hv)
  have sub := (U.part_min H X F p (C.erase v)).2 m ((U.part_min H X F p C).1.sub (erase_subset ..))
  have fee : 256 ≤ U.h m * U.K := by
    have le : decay m ≤ 1/3 := by
      simpa [decay] using (show decay m ≤ decay 1 from
        pow_le_pow_of_le_one (by norm_num) (by norm_num) deep)
    rw [Scale.h,ite_eq_right (Nat.ne_of_gt deep)]
    linarith only [U.Kbig.1,mul_le_mul_of_nonneg_right le U.kp.le]
  rw [mass,sum_singleton,sdiff_singleton_eq_erase] at low
  change _ + _ + _ ≤ U.part H X F p C at low
  linarith only [up,low,sub,mul_le_mul_of_nonneg_right fee (hp v).le,U.Pool_nn X {v} hp]

end
end Half.Root.Scale
