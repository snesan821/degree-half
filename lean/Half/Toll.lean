import Half.Transfer

/-! Simple graphs and the tolls of uncovered edges. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} {H : E → Finset V} {F Y : Finset E} {X : Dep V}
  {p q : V → ℝ} {e : E} {C S : Finset V} {P Q : Finset (Finset V)} {v : V}

def Simple [DecidableEq V] (H : E → Finset V) (F : Finset E) :=
  (∀ e ∈ F, ∃ i j, i ≠ j ∧ H e = {i,j}) ∧ Set.InjOn H (F : Set E)

lemma Simple.sub [DecidableEq V] (h : Simple H F) (s : Y ⊆ F) : Simple H Y :=
  ⟨fun _ he => h.1 _ (s he),fun _ ha _ hb => h.2 (s ha) (s hb)⟩

def covered (P : Finset (Finset V)) (S : Finset V) := ∃ C ∈ P, S ⊆ C

open Classical in
def toll (P : Finset (Finset V)) (p : V → ℝ) (S : Finset V) :=
  if h : ¬ covered P S ∧ S.Nonempty then S.inf' h.2 p else 0

lemma toll_nn (hp : Pos p) (P : Finset (Finset V)) (S : Finset V) : 0 ≤ toll P p S := by
  unfold toll
  split
  · exact le_inf' _ _ fun i _ => (hp i).le
  exact le_rfl

lemma toll_zero (p : V → ℝ) (c : covered P S) : toll P p S = 0 := by
  unfold toll; split <;> tauto

lemma toll_mono (hp : Pos p) (c : covered P S → covered Q S) :
    toll Q p S ≤ toll P p S := by
  by_cases h : covered Q S
  · rw [toll_zero p h]
    exact toll_nn hp _ _
  have h' := mt c h
  unfold toll
  split_ifs <;> first | rfl | tauto

lemma toll_plus (P : Finset (Finset V)) (p q : V → ℝ) (S : Finset V) :
    toll P p S + toll P q S ≤ toll P (p+q) S := by
  unfold toll
  split
  · exact le_inf' _ _ fun j hj => add_le_add (inf'_le _ hj) (inf'_le _ hj)
  simp

lemma toll_scale (P : Finset (Finset V)) (p : V → ℝ) {c : ℝ} (hc : 0 < c) (S : Finset V) :
    toll P (c • p) S = c*toll P p S := by
  unfold toll
  split
  · rename_i h
    obtain ⟨i,hi,lo⟩ := exists_mem_eq_inf' h.2 p
    refine le_antisymm ?_ (le_inf' _ _ fun j hj => mul_le_mul_of_nonneg_left (inf'_le _ hj) hc.le)
    rw [lo]
    exact inf'_le (c • p) hi
  simp

def live [DecidableEq V] (H : E → Finset V) (F : Finset E) := F.biUnion H

variable [DecidableEq V]
lemma endpoints (pair : ∃ i j, i ≠ j ∧ S = {i,j}) (p : V → ℝ) :
    ∃ v ∈ S, ∃ w, v ≠ w ∧ S = {v,w} ∧ p w ≤ p v := by
  obtain ⟨i,j,ne,rfl⟩ := pair
  rcases le_total (p j) (p i) with h|h
  · exact ⟨i,by simp,j,ne,rfl,h⟩
  exact ⟨j,by simp,i,ne.symm,pair_comm ..,h⟩

lemma toll_pair {i j : V} (off : ¬ covered P {i,j}) (le : p j ≤ p i) :
    toll P p {i,j} = p j := by
  have k : ¬ covered P {i,j} ∧ ({i,j}:Finset V).Nonempty := ⟨off,by simp⟩
  unfold toll
  rw [dite_eq_left k]
  exact le_antisymm (inf'_le _ (by simp)) (le_inf' _ _ (by simp [le]))

lemma incident_bound (edges : Local X H F) (simple : Simple H F) (hp : Pos p)
    (C : Finset V) (v : V) (P : Finset (Finset V)) :
    ∑ e ∈ (internal H F C).filter (fun e => v ∈ H e), toll P p (H e) ≤
      ∑ j ∈ C ∩ ball X v 1, p j := by
  let I := (internal H F C).filter (fun e => v ∈ H e)
  have ends (e) (he : e ∈ I) : ∃ j, H e = {v,j} := by
    obtain ⟨h,hv⟩ := mem_filter.mp he
    obtain ⟨i,j,_,k⟩ := simple.1 e (mem_internal.mp h).1
    rw [k] at hv ⊢
    rcases mem_insert.mp hv with rfl|hj
    · exact ⟨j,rfl⟩
    obtain rfl := mem_singleton.mp hj
    exact ⟨i,pair_comm ..⟩
  let : Nonempty V := ⟨v⟩
  choose! f spec using ends
  have sub : I.image f ⊆ C ∩ ball X v 1 := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    obtain ⟨h,hv⟩ := mem_filter.mp he
    obtain ⟨hf,hc⟩ := mem_internal.mp h
    have k : f e ∈ H e := by rw [spec e he]; simp
    exact mem_inter.mpr ⟨hc k,next.mpr (edges e hf _ hv k)⟩
  apply le_trans _ (hp.sum_mono sub)
  have inj : Set.InjOn f I := by
    intro e he g hg eq
    exact simple.2 (mem_internal.mp (mem_filter.mp he).1).1 (mem_internal.mp (mem_filter.mp hg).1).1
      (by rw [spec _ he,spec _ hg,eq])
  rw [sum_image inj]
  apply sum_le_sum
  intro e he
  unfold toll
  split
  · exact inf'_le _ (by rw [spec _ he]; simp)
  exact (hp _).le

end
end Half.Root.Scale
