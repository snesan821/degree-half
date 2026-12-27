import Half.Prices

/-! Dependency graphs, the polynomials `Q` and vectors that are good on a set. Part of Lemma 5 of the paper. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V : Type} [DecidableEq V]

structure Dep (V : Type) where
  N : V → Finset V
  self : ∀ v, v ∈ N v
  rev : ∀ i j, i ∈ N j → j ∈ N i

namespace Dep
variable (D : Dep V) {S A B C : Finset V} {i j : V} {z w : V → ℝ}

def Clique (B : Finset V) := ∀ i ∈ B, B ⊆ D.N i

def Indep (S : Finset V) := ∀ i ∈ S, ∀ j ∈ S, j ∈ D.N i → i = j

open Classical in
def sets (S : Finset V) := S.powerset.filter D.Indep

omit [DecidableEq V] in
@[simp] lemma mem_sets : A ∈ D.sets S ↔ A ⊆ S ∧ D.Indep A := by
  classical
  simp [sets]

def Q (S : Finset V) (z : V → ℝ) := ∑ A ∈ D.sets S, ∏ j ∈ A, -z j

omit [DecidableEq V] in
@[simp] lemma Q_empty (z : V → ℝ) : D.Q ∅ z = 1 := by
  have h : D.sets ∅ = {∅} := by ext; simp [Indep]; rintro rfl; simp
  simp [Q,h]

omit [DecidableEq V] in
lemma Q_congr (h : ∀ i ∈ S, z i = w i) : D.Q S z = D.Q S w :=
  sum_congr rfl fun _ ha => prod_congr rfl fun _ hi => congrArg Neg.neg (h _ ((D.mem_sets.mp ha).1 hi))

omit [DecidableEq V] in
lemma Q_cont (S : Finset V) : Continuous (D.Q S) := by
  unfold Q
  exact continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => (continuous_apply i).neg

lemma Q_rec (hi : i ∈ S) (z : V → ℝ) :
    D.Q S z = D.Q (S.erase i) z - z i * D.Q (S \ D.N i) z := by
  have ex : (D.sets S).filter (fun A => i ∉ A) = D.sets (S.erase i) := by
    ext A
    simp only [mem_filter,mem_sets,subset_iff,mem_erase]
    grind
  have del (A : Finset V) (ha : A ∈ (D.sets S).filter (fun A => i ∈ A)) :
      A.erase i ∈ D.sets (S \ D.N i) := by
    obtain ⟨a,h⟩ := mem_filter.mp ha
    obtain ⟨sub,ind⟩ := D.mem_sets.mp a
    apply D.mem_sets.mpr
    exact ⟨fun j hj => mem_sdiff.mpr ⟨sub (mem_erase.mp hj).2,fun n =>
      (mem_erase.mp hj).1 (ind i h j (mem_erase.mp hj).2 n).symm⟩,
      fun _ hx _ hy => ind _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2⟩
  have no (A : Finset V) (ha : A ∈ D.sets (S \ D.N i)) (j : V) (hj : j ∈ A) :
      j ∉ D.N i := (mem_sdiff.mp ((D.mem_sets.mp ha).1 hj)).2
  have ins (A : Finset V) (ha : A ∈ D.sets (S \ D.N i)) :
      insert i A ∈ (D.sets S).filter (fun A => i ∈ A) := by
    obtain ⟨sub,ind⟩ := D.mem_sets.mp ha
    refine mem_filter.mpr ⟨D.mem_sets.mpr ⟨insert_subset hi (sub.trans sdiff_subset),?_⟩,
      mem_insert_self ..⟩
    intro a ha' b hb h
    rcases mem_insert.mp ha' with rfl|u <;> rcases mem_insert.mp hb with rfl|v
    · rfl
    · exact (no _ ha _ v h).elim
    · exact (no _ ha _ u (D.rev _ _ h)).elim
    · exact ind _ u _ v h
  unfold Q
  rw [← sum_filter_add_sum_filter_not _ (fun A => i ∈ A),ex,sub_eq_add_neg,add_comm,
    ← neg_mul,mul_sum]
  congr 1
  apply sum_bij' (fun A _ => A.erase i) (fun A _ => insert i A) del ins
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (fun hi' => no _ h _ hi' (D.self _))
  · intro A ha
    exact (mul_prod_erase A _ (mem_filter.mp ha).2).symm

def Good (C : Finset V) (z : V → ℝ) := ∀ S ⊆ C, 0 ≤ D.Q S z

lemma coord (g : D.Good C z) (hi : i ∈ C) : z i ≤ 1 := by
  have h := g {i} (singleton_subset_iff.mpr hi)
  have e : {i} \ D.N i = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr (D.self i))
  rw [D.Q_rec (mem_singleton_self i),e,erase_singleton,Q_empty,mul_one] at h
  exact sub_nonneg.mp h

lemma uniform {N : ℕ} (hn : 1 ≤ N) (bd : ∀ j, (D.N j).card ≤ N) (C : Finset V) :
    D.Good C (fun _ => 1 / (4*N)) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  let z : V → ℝ := fun _ => 1 / (4*N)
  let b : ℝ := 1 - 1 / (2*N)
  have hN : (0:ℝ) < N := by linarith
  have hb : 0 < b := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have b1 : b ≤ 1 := sub_le_self _ (by positivity)
  suffices ∀ S, 0 < D.Q S z ∧ ∀ i ∈ S, b * D.Q (S.erase i) z ≤ D.Q S z from
    fun S _ => (this S).1.le
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have go (i : V) (hi : i ∈ S) : b * D.Q (S.erase i) z ≤ D.Q S z := by
      let U := S \ D.N i
      let T := (S.erase i) \ U
      have sub : U ⊆ S.erase i := fun j hj => mem_erase.mpr
        ⟨fun h => (mem_sdiff.mp hj).2 (h ▸ D.self i),(mem_sdiff.mp hj).1⟩
      have sz : T.card ≤ N := by
        apply le_trans _ (bd i)
        apply card_le_card
        exact fun j hj => by
          obtain ⟨hj,h⟩ := mem_sdiff.mp hj
          by_contra n
          exact h (mem_sdiff.mpr ⟨(mem_erase.mp hj).2,n⟩)
      have iter (A : Finset V) (ha : A ⊆ T) :
          b^A.card * D.Q U z ≤ D.Q (U ∪ A) z := by
        induction A using Finset.induction_on with
        | empty => simp
        | @insert j A nj step =>
          have s := insert_subset_iff.mp ha
          have ss : U ∪ insert j A ⊂ S :=
            Finset.ssubset_of_subset_of_ssubset (union_subset sub (ha.trans sdiff_subset)) (erase_ssubset hi)
          have h := (ih _ ss).2 j (mem_union_right _ (mem_insert_self ..))
          rw [union_insert,erase_insert (by simp [nj,(mem_sdiff.mp s.1).2])] at h
          rw [union_insert,card_insert_of_notMem nj,pow_succ',mul_assoc]
          exact (mul_le_mul_of_nonneg_left (step s.2) hb.le).trans h
      have it := iter T Subset.rfl
      rw [show U ∪ T = S.erase i from union_sdiff_of_subset sub] at it
      have power : 1/2 ≤ b^T.card := by
        apply le_trans _ (pow_le_pow_of_le_one hb.le b1 sz)
        have h := one_add_mul_le_pow (a:=-(1/(2*(N:ℝ)))) (by
          have : 0 < 1 - 1/(2*(N:ℝ)) := hb
          linarith) N
        rw [← sub_eq_add_neg] at h
        exact le_trans (by field_simp; norm_num) h
      have u := (ih U (Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset hi))).1
      have k := (mul_le_mul_of_nonneg_right power u.le).trans it
      rw [D.Q_rec hi]
      change b * D.Q (S.erase i) z ≤ D.Q (S.erase i) z - 1/(4*N)*D.Q U z
      unfold b
      field_simp
      linarith
    refine ⟨?_,go⟩
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    exact lt_of_lt_of_le (mul_pos hb (ih _ (erase_ssubset hi)).1) (go i hi)

end Dep
end
end Half.Root
