import Half.Deletion
namespace Half.Rows
open Finset Par Real
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ} {X : Finset (Sym2 V)} {p : V → ℝ}
  (bX : Board d X) (hd : 47 ≤ log d)

lemma columns (hp : Pos p) (i : ℕ) :
    ∑ j, (original X bX hd).mass univ p i j ≤ (D d i : ℝ) * ∑ j, p j := by
  simp only [mass,original,univ_inter]
  have sym (j : V) : ball X j (r d i) = univ.filter (fun k => j ∈ ball X k (r d i)) := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨ball_symm,ball_symm⟩
  calc
    _ = ∑ j : V, ∑ k : V, if j ∈ ball X k (r d i) then p k else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter,← sym]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro j _
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ball_card bX j (r d i)) (hp j).le

lemma initial_rates (hp : Pos p) (m : ℕ) :
    (original X bX hd).rates univ p (fun i _ => (D d i : ℝ)) m ≤ eps d * d / 4 * ∑ j, p j := by
  have nn : 0 ≤ ∑ j, p j := sum_nonneg fun j _ => (hp j).le
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_sum hd m) nn)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have h := (mem_Icc.mp hi).1
  have dp : 0 < (D d i : ℝ) := by exact_mod_cast D_pos d i
  have lg : log ((D d i : ℝ) / G d i) ≤ A d i :=
    log_le_log (div_pos dp (G_pos _ _)) (div_le_self dp.le ((original X bX hd).floorG i h))
  unfold ratio
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_div,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (b_pos hd i).le
  have h1 := mul_le_mul_of_nonneg_left lg nn
  have h2 : (∑ j, (original X bX hd).mass univ p i j) / D d i ≤ ∑ j, p j :=
    (div_le_iff₀ dp).mpr (by rw [mul_comm]; exact columns bX hd hp i)
  linarith only [h1,h2]

/-- The fresh-terminal estimate also works for the initial part. Use x=p. -/
lemma initial_part (hp : Pos p) (F : Finset (Sym2 V)) :
    (original X bX hd).part F p univ ≤ 4 * (eps d * d) * ∑ j, p j := by
  let U := original X bX hd
  rcases (univ : Finset V).eq_empty_or_nonempty with emp|ne
  · change U.part F p univ ≤ _
    rw [emp,U.part_empty hd hp,sum_empty,mul_zero]
  let m := Fintype.card V
  let s := fun i (_ : V) => (D d i : ℝ)
  have ok : Valid d s := fun i hi _ => (growth hd hi).2
  have feas : Feasible d univ p s p := ⟨ok,fun j hj => ⟨hp j,hp.le_total hj⟩⟩
  have al := deepest hd (univ : Finset V)
  have nn : 0 ≤ ∑ j, p j := sum_nonneg fun j _ => (hp j).le
  have fee' := mul_le_mul_of_nonneg_right (fee_upper hd al.2) nn
  have f := U.fresh (F:=F) hd hp ok ne al.2
  have ep : 0 ≤ eps d * d := mul_nonneg (eps_pos hd).le (by positivity)
  have z : a d (m+1) * (2 + A d (m+1)) ≤ eps d * d / 4 := by
    apply (fresh_le hd (show 1 ≤ m+1 by omega)).trans
    apply div_le_div_of_nonneg_left ep (by norm_num)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  apply (U.part_le hd hp al feas).trans
  unfold block charge
  dsimp only [s,U,m] at *
  linarith only [f,fee',initial_rates bX hd hp (Fintype.card V),
    mul_le_mul_of_nonneg_right z nn,mul_nonneg ep nn]

lemma J_upper (hp : Pos p) (F : Finset (Sym2 V)) :
    (original X bX hd).J F p ≤ 4 * (eps d * d) * ∑ j, p j := by
  apply ((original X bX hd).optimal F p).2 _ whole |>.trans
  have z (e : Sym2 V) : toll {univ} p e = 0 := by
    have h : covered {univ} e := ⟨_,mem_singleton_self _,fun _ _ => mem_univ _⟩
    simp [toll,h]
  simp only [total,z,sum_const_zero,sum_singleton,zero_add]
  exact initial_part bX hd hp F

end
end Half.Rows
