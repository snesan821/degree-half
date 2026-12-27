import Half.Coarea
namespace Half
open Finset Real Par
noncomputable section
variable {V : Type} [DecidableEq V] {d : ℕ} {F : Finset (Sym2 V)} {R S : Finset V}
  {p u : V → ℝ} {z : ℝ}

omit [DecidableEq V] in
lemma inside_mk {i j : V} : Inside S s(i,j) ↔ i ∈ S ∧ j ∈ S := by
  simp [Inside,Sym2.mem_iff,or_imp,forall_and]

lemma exits (hp : Pos p) (u : V → ℝ)
    (closed : ∀ i ∈ R, ∀ j, s(i,j) ∈ F → j ∈ S) :
    variation F p (mask S fun j => (u j)^2) ≤ variation (internal F S) p (fun j => (u j)^2) +
      ∑ e ∈ F, pe (mask (S \ R) fun j => p j * (u j)^2) e := by
  classical
  unfold variation internal
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro he
    simp only [osc_mk,pe_mk,ce_mk,inside_mk]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have nn (k : V) : 0 ≤ mask (S \ R) (fun j => p j * (u j)^2) k := by
        unfold mask; split
        · exact mul_nonneg (hp k).le (sq_nonneg _)
        exact le_rfl
      simp only [hi,hj,and_self,ite_true,mask,mem_sdiff,true_and,le_add_iff_nonneg_right]
      simpa [mask,hi,hj] using add_nonneg (nn i) (nn j)
    · have ri : i ∉ R := fun h => hj (closed i h j he)
      simpa [mask,hi,hj,ri,abs_of_nonneg (sq_nonneg (u i))] using
        mul_le_mul_of_nonneg_right (min_le_left (p i) (p j)) (sq_nonneg (u i))
    · have rj : j ∉ R := fun h => hi (closed j h i (Sym2.eq_swap ▸ he))
      simpa [mask,hi,hj,rj,abs_of_nonneg (sq_nonneg (u j))] using
        mul_le_mul_of_nonneg_right (min_le_right (p i) (p j)) (sq_nonneg (u j))
    simp [mask,hi,hj]

def support (S : Finset V) (u : V → ℝ) := S.filter (fun j => u j ≠ 0)

lemma coarea_support (hp : Pos p) (exp : ∀ A ⊆ support S u, z * (∑ j ∈ A, p j) ≤ cut F p A) :
    z * T p u S ≤ variation F p (mask S fun j => (u j)^2) := by
  have eq : T p u S = ∑ j ∈ support S u, p j * mask S (fun j => (u j)^2) j := by
    unfold support T
    rw [sum_filter]
    exact sum_congr rfl fun j hj => by by_cases h : u j = 0 <;> simp [mask,hj,h]
  rw [eq]
  refine coarea hp ?_ ?_ exp
  · intro j hj
    simp [mask,(mem_filter.mp hj).1,sq_nonneg]
  intro j hj
  by_cases h : j ∈ S
  · have : u j = 0 := by simpa [support,h] using hj
    simp [mask,this]
  simp [mask,h]

variable [Fintype V]

/-- A common shell inequality. R = S gives the global estimate when no edge leaves S. -/
theorem shell (hd : 47 ≤ log d) (hp : Pos p) (b : Board d F)
    (en : energy F p u ≤ 2/eps d) (sub : R ⊆ S)
    (closed : ∀ i ∈ R, ∀ j, s(i,j) ∈ F → j ∈ S)
    (exp : ∀ A ⊆ support S u, z*d * (∑ j ∈ A, p j) ≤ cut F p A) :
    z * T p u S ≤ 2 * √(2 * T p u S / (eps d * d)) + T p u S - T p u R := by
  have ep := eps_pos hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast d_pos hd
  have tn := T_nn hp u S
  have er := energy_nn hp F u
  have rad : √(d * energy F p u * T p u S) ≤ d * √(2 * T p u S / (eps d * d)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    calc
      _ ≤ d * (2/eps d) * T p u S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left en dp.le) tn
      _ = _ := by field_simp
  have ext := mask_cost b (S \ R) (x:=fun j => p j * (u j)^2)
    (fun j => mul_nonneg (hp j).le (sq_nonneg _))
  have part : (∑ j ∈ S \ R, p j * (u j)^2) = T p u S - T p u R :=
    eq_sub_of_add_eq (sum_sdiff sub)
  rw [part] at ext
  have lo := (coarea_support hp exp).trans (exits hp u closed)
  have k := lo.trans (add_le_add (variation_bound hp b u S) ext)
  apply le_of_mul_le_mul_left _ dp
  linarith only [k,rad]

lemma cap_bound {C : Finset V} {m : ℕ} (hd : 47 ≤ log d) (hp : Pos p) (b : Board d F)
    (ex : Expanded d F p C m) (en : energy (internal F C) p u ≤ 2/eps d)
    (half : 2*(support C u).card ≤ C.card) : T p u C ≤ cap d m := by
  have he := eps_pos hd
  have hh := hs_pos hd m
  have dp : 0 < (d:ℝ) := by exact_mod_cast d_pos hd
  have tn := T_nn hp u C
  have k := shell (R:=C) (S:=C) (z:=hs d m) hd hp (b.sub (internal_sub F C)) en Subset.rfl
    (fun _ _ j hj => (mem_internal.mp hj).2 j (by simp))
    (fun A h => ex.half A (h.trans (filter_subset _ _))
      ((Nat.mul_le_mul_left _ (card_le_card h)).trans half))
  rw [add_sub_cancel_right] at k
  rcases tn.eq_or_lt with h|h
  · rw [← h]; unfold cap; positivity
  have sq := pow_le_pow_left₀ (mul_nonneg hh.le tn) k 2
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at sq
  unfold cap
  rw [le_div_iff₀ (by positivity)]
  field_simp at sq
  linarith only [sq]

end
end Half
