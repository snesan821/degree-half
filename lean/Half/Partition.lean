import Half.Shape
import Half.Reply
namespace Half
open Finset Par
noncomputable section
variable {V : Type} {d : ℕ} {F : Finset (Sym2 V)} {C S : Finset V} {P : Finset (Finset V)}
  {p q : V → ℝ} {e : Sym2 V}

/-- Empty blocks are allowed for the remainder of a split. Their cost is zero. -/
structure Partition (P : Finset (Finset V)) : Prop where
  cover : ∀ v, ∃ C ∈ P, v ∈ C
  uniq : ∀ v, ∀ A ∈ P, ∀ B ∈ P, v ∈ A → v ∈ B → A = B

def covered (P : Finset (Finset V)) (e : Sym2 V) := ∃ C ∈ P, Inside C e

open Classical in
def toll (P : Finset (Finset V)) (p : V → ℝ) (e : Sym2 V) :=
  if covered P e then 0 else ce p e

lemma toll_nn (hp : Pos p) (P : Finset (Finset V)) (e : Sym2 V) : 0 ≤ toll P p e := by
  unfold toll; split; exact le_rfl; exact hp.ce e

lemma toll_scale {c : ℝ} (hc : 0 < c) : toll P (c • p) e = c * toll P p e := by
  unfold toll
  split
  · rw [mul_zero]
  induction e using Sym2.inductionOn
  simp only [ce_mk,Pi.smul_apply,smul_eq_mul,mul_min_of_nonneg _ _ hc.le]

lemma toll_plus (P : Finset (Finset V)) (p q : V → ℝ) (e : Sym2 V) :
    toll P p e + toll P q e ≤ toll P (p+q) e := by
  unfold toll
  split
  · simp
  induction e using Sym2.inductionOn
  exact le_min (add_le_add (min_le_left ..) (min_le_left ..))
    (add_le_add (min_le_right ..) (min_le_right ..))

variable [DecidableEq V]

def divide (P : Finset (Finset V)) (C S : Finset V) :=
  insert S (insert (C \ S) (P.erase C))

lemma Partition.divide (h : Partition P) (hc : C ∈ P) (sub : S ⊆ C) :
    Partition (Half.divide P C S) := by
  constructor
  · intro v
    obtain ⟨A,ha,hv⟩ := h.cover v
    by_cases a : A = C
    · subst A
      by_cases k : v ∈ S
      · exact ⟨S,by simp [Half.divide],k⟩
      exact ⟨C \ S,by simp [Half.divide],mem_sdiff.mpr ⟨hv,k⟩⟩
    exact ⟨A,by simp [Half.divide,a,ha],hv⟩
  intro v A ha B hb va vb
  have alt {D : Finset V} (hd : D ∈ Half.divide P C S) (hv : v ∈ D) :
      (D = S ∧ v ∈ S) ∨ (D = C \ S ∧ v ∈ C ∧ v ∉ S) ∨ (D ∈ P ∧ v ∉ C) := by
    simp only [Half.divide,mem_insert,mem_erase] at hd
    rcases hd with rfl|rfl|⟨ne,k⟩
    · exact .inl ⟨rfl,hv⟩
    · exact .inr (.inl ⟨rfl,mem_sdiff.mp hv⟩)
    exact .inr (.inr ⟨k,fun t => ne (h.uniq v D k C hc hv t)⟩)
  have q := h.uniq v A
  have := fun k : v ∈ S => sub k
  rcases alt ha va with h1|h1|h1 <;> rcases alt hb vb with h2|h2|h2 <;> grind

lemma toll_divide (hp : Pos p) (S : Finset V) (F : Finset (Sym2 V)) :
    (∑ e ∈ F, toll (divide P C S) p e) ≤ (∑ e ∈ F, toll P p e) + cut (internal F C) p S := by
  classical
  unfold cut internal
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have upper : toll (divide P C S) p e ≤ ce p e := by
    unfold toll; split; exact hp.ce e; exact le_rfl
  have nn : 0 ≤ if Inside C e then (if Cross S e then ce p e else 0) else 0 := by
    split_ifs <;> first | exact hp.ce e | exact le_rfl
  by_cases h : covered P e
  · have z : toll P p e = 0 := by simp [toll,h]
    rw [z,zero_add]
    by_cases k : covered (divide P C S) e
    · simpa [toll,k] using nn
    obtain ⟨A,ha,he⟩ := h
    have eq : A = C := by
      by_contra a
      exact k ⟨A,by simp [divide,a,ha],he⟩
    subst A
    have cross : Cross S e := by
      constructor
      · by_contra! n
        exact k ⟨C \ S,by simp [divide],fun j hj => mem_sdiff.mpr ⟨he j hj,n j hj⟩⟩
      by_contra! n
      exact k ⟨S,by simp [divide],n⟩
    simpa [he,cross] using upper
  exact upper.trans (by simpa [toll,h] using le_add_of_nonneg_right (a:=ce p e) nn)

variable [Fintype V]

omit [DecidableEq V] in
lemma whole : Partition ({univ} : Finset (Finset V)) := by
  exact ⟨fun v => ⟨univ,mem_singleton_self _,mem_univ _⟩,
    fun _ _ h _ k _ _ => (mem_singleton.mp h).trans (mem_singleton.mp k).symm⟩

namespace Rows
variable (U : Rows V d)

def total (F : Finset (Sym2 V)) (p : V → ℝ) (P : Finset (Finset V)) :=
  (∑ e ∈ F, toll P p e) + ∑ C ∈ P, U.part F p C

open Classical in
def best (F : Finset (Sym2 V)) (p : V → ℝ) :=
  (univ.filter (Partition (V:=V))).exists_min_image (U.total F p)
    ⟨{univ},mem_filter.mpr ⟨mem_univ _,whole⟩⟩ |>.choose

def J (F : Finset (Sym2 V)) (p : V → ℝ) := U.total F p (U.best F p)

lemma optimal (F : Finset (Sym2 V)) (p : V → ℝ) : Partition (U.best F p) ∧
    ∀ P, Partition P → U.J F p ≤ U.total F p P := by
  classical
  have k := ((univ.filter (Partition (V:=V))).exists_min_image (U.total F p)
    ⟨{univ},mem_filter.mpr ⟨mem_univ _,whole⟩⟩).choose_spec
  exact ⟨(mem_filter.mp k.1).2,fun P h => k.2 P (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

lemma J_nn (hd : 47 ≤ Real.log d) (hp : Pos p) (F : Finset (Sym2 V)) :
    0 ≤ U.J F p := add_nonneg (sum_nonneg fun _ _ => toll_nn hp _ _)
      (sum_nonneg fun _ _ => U.part_nn hd hp _ _)

lemma J_scale (hd : 47 ≤ Real.log d) (hp : Pos p) {c : ℝ} (hc : 0 < c) (F : Finset (Sym2 V)) :
    U.J F (c • p) = c * U.J F p := by
  have h (P : Finset (Finset V)) : U.total F (c • p) P = c * U.total F p P := by
    simp only [total,toll_scale hc,U.part_scale hd hp hc,← mul_sum,mul_add]
  apply le_antisymm
  · exact ((U.optimal F _).2 _ (U.optimal F p).1).trans_eq (h _)
  unfold J
  rw [h]
  exact mul_le_mul_of_nonneg_left ((U.optimal F p).2 _ (U.optimal F (c • p)).1) hc.le

lemma J_plus (hd : 47 ≤ Real.log d) (hp : Pos p) (hq : Pos q) (F : Finset (Sym2 V)) :
    U.J F p + U.J F q ≤ U.J F (p+q) := by
  have k := (U.optimal F (p+q)).1
  apply (add_le_add ((U.optimal F _).2 _ k) ((U.optimal F _).2 _ k)).trans
  unfold J total
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib]
  exact add_le_add (sum_le_sum fun e _ => toll_plus _ _ _ e)
    (sum_le_sum fun C _ => U.part_plus hd hp hq _ C)

end Rows
end
end Half
