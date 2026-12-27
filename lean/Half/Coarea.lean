import Half.Balls
namespace Half
open Finset Real
noncomputable section
variable {V : Type} {d : ℕ} {F : Finset (Sym2 V)} {C S : Finset V}
  {p g u : V → ℝ} {z : ℝ}

def osc (g : V → ℝ) (e : Sym2 V) := Sym2.lift ⟨fun i j => |g i-g j|,fun _ _ => abs_sub_comm _ _⟩ e
@[simp] lemma osc_mk (i j : V) : osc g s(i,j) = |g i - g j| := rfl

def variation (F : Finset (Sym2 V)) (p g : V → ℝ) := ∑ e ∈ F, ce p e * osc g e

lemma Pos.ce {p : V → ℝ} (hp : Pos p) (e : Sym2 V) : 0 ≤ Half.ce p e :=
  e.inductionOn fun i j => le_min (hp i).le (hp j).le

lemma variation_nn (hp : Pos p) (F : Finset (Sym2 V)) (g : V → ℝ) :
    0 ≤ variation F p g := by
  apply sum_nonneg
  intro e _
  exact mul_nonneg (hp.ce e) (e.inductionOn fun _ _ => abs_nonneg _)

/-- Finite layer cake. Erase a minimum even if there are ties at height zero. -/
theorem coarea (hp : Pos p) (nn : ∀ i ∈ S, 0 ≤ g i) (off : ∀ i ∉ S, g i = 0)
    (exp : ∀ T ⊆ S, z * (∑ j ∈ T, p j) ≤ cut F p T) :
    z * (∑ j ∈ S, p j * g j) ≤ variation F p g := by
  classical
  induction S using Finset.strongInductionOn generalizing g with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simpa using variation_nn hp F g
    obtain ⟨v,hv,hmin⟩ := exists_min_image S g ne
    let t := g v
    let f := fun j => if j ∈ S then g j - t else 0
    have ht : 0 ≤ t := nn v hv
    have shift : variation F p g = variation F p f + t * cut F p S := by
      unfold variation cut
      rw [sum_filter,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      induction e using Sym2.inductionOn with
      | _ i j =>
        simp only [osc_mk,cross_mk]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp [hi,hj,f]
        · have h : t ≤ g i := hmin _ hi
          simp [hi,hj,f,off j hj,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (nn i hi)]
          ring
        · have h : t ≤ g j := hmin _ hj
          rw [abs_sub_comm (g i) (g j), abs_sub_comm (f i) (f j)]
          simp [hi,hj,f,off i hi,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (nn j hj)]
          ring
        · simp [hi,hj,f,off i hi,off j hj]
    have id : ∑ j ∈ S, p j * g j = (∑ j ∈ S.erase v, p j * f j) + t * ∑ j ∈ S, p j := by
      rw [sum_erase_eq_sub (f:=fun j => p j * f j) hv,show f v = 0 by simp [f,hv,t],
        mul_zero,sub_zero,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      simp only [f,hj,ite_true]
      ring
    have k := ih (S.erase v) (erase_ssubset hv) (g:=f)
      (fun j hj => by
        have h := (mem_erase.mp hj).2
        simpa [f,h] using hmin j h)
      (fun j hj => by
        by_cases h : j ∈ S
        · have : j = v := by simpa [h] using hj
          simp [f,this,hv,t]
        simp [f,h])
      (fun T h => exp T (h.trans (erase_subset _ _)))
    rw [shift,id,mul_add]
    exact add_le_add k (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (exp S Subset.rfl) ht)

def T (p u : V → ℝ) (S : Finset V) := ∑ j ∈ S, p j * (u j)^2

lemma T_nn (hp : Pos p) (u : V → ℝ) (S : Finset V) : 0 ≤ T p u S :=
  sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)

lemma T_mono (hp : Pos p) (u : V → ℝ) (h : S ⊆ C) : T p u S ≤ T p u C :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => mul_nonneg (hp i).le (sq_nonneg _)

lemma energy_sub (hp : Pos p) (u : V → ℝ) {Y : Finset (Sym2 V)} (sub : Y ⊆ F) :
    energy Y p u ≤ energy F p u :=
  sum_le_sum_of_subset_of_nonneg sub fun e _ _ => mul_nonneg (hp.ce e)
    (e.inductionOn fun _ _ => sq_nonneg _)

variable [DecidableEq V] [Fintype V]

/-- The second inequality in (19), applied only to internal edges. -/
theorem variation_bound (hp : Pos p) (b : Board d F) (u : V → ℝ) (S : Finset V) :
    variation (internal F S) p (fun i => (u i)^2) ≤
      2 * √(d * energy F p u * T p u S) := by
  let Y := internal F S
  let a := fun e => √(ce p e * sq u e)
  let c := fun e => √(ce p e * (pe u e)^2)
  have ha (e : Sym2 V) : (a e)^2 = ce p e * sq u e :=
    sq_sqrt (mul_nonneg (hp.ce e) (e.inductionOn fun _ _ => sq_nonneg _))
  have hc (e : Sym2 V) : (c e)^2 = ce p e * (pe u e)^2 :=
    sq_sqrt (mul_nonneg (hp.ce e) (sq_nonneg _))
  have eq : variation Y p (fun i => (u i)^2) = ∑ e ∈ Y, a e * c e := by
    apply sum_congr rfl
    intro e _
    refine (sq_eq_sq₀ (mul_nonneg (hp.ce e) ?_) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp ?_
    · induction e using Sym2.inductionOn; exact abs_nonneg _
    rw [mul_pow (a e), ha,hc,mul_pow]
    induction e using Sym2.inductionOn; simp only [osc_mk,sq_abs,sq_mk,pe_mk]
    ring
  have bound : ∑ e ∈ Y, (c e)^2 ≤ 2 * (d * T p u S) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mask_cost (b.sub (internal_sub F S)) S
      (x:=fun i => p i * (u i)^2) (fun i => mul_nonneg (hp i).le (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    rw [hc]
    induction e using Sym2.inductionOn with
    | _ i j =>
      have h := (mem_internal.mp he).2
      simp only [pe_mk,ce_mk,mask,h i (by simp),h j (by simp),ite_true]
      linarith only [mul_nonneg (le_min (hp i).le (hp j).le) (sq_nonneg (u i - u j)),
        mul_le_mul_of_nonneg_right (min_le_left (p i) (p j)) (sq_nonneg (u i)),
        mul_le_mul_of_nonneg_right (min_le_right (p i) (p j)) (sq_nonneg (u j))]
  have cs := sum_mul_sq_le_sq_mul_sq Y a c
  have en := energy_nn hp F u
  have tn := T_nn hp u S
  have le : ∑ e ∈ Y, (a e)^2 ≤ energy F p u := by
    simp_rw [ha]; exact energy_sub hp _ (internal_sub F S)
  rw [eq]
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  exact cs.trans ((mul_le_mul le bound (sum_nonneg fun _ _ => sq_nonneg _) en).trans
    (by nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) en) tn]))

end
end Half
