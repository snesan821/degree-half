import Half.LogCost

/-! The regret of a vector that is optimal for another test. Lemma 6 of the paper. -/

namespace Half.Root
open Finset Real
noncomputable section

/-- The quadratic loss can be chosen separately for each sign. -/
lemma log_lower {t c : ℝ} (hc : 0 < c) (ht : -(1/2) ≤ t)
    (h : 1 ≤ 2*c*(1+min 0 t)) : t - c*t^2 ≤ log (1+t) := by
  let f := fun x : ℝ => log (1+x) - x + c*x^2
  let g := fun x : ℝ => (1+x)⁻¹ * 1 - 1 + c*(2*x)
  have der (x : ℝ) (hx : -(1/2) ≤ x) : HasDerivAt f (g x) x := by
    have d := (hasDerivAt_id' x).const_add 1
    refine (((d.log (by linarith : 1+x ≠ 0)).sub (hasDerivAt_id' x)).add
      (((hasDerivAt_id' x).pow 2).const_mul c)).congr_deriv ?_
    simp [g,div_eq_inv_mul]
  have idg (x : ℝ) (hx : -(1/2) ≤ x) :
      (1+x)*g x = x*(2*c*(1+x)-1) := by
    have : 0 < 1+x := by linarith
    unfold g
    field_simp
    ring
  have out : f 0 ≤ f t := by
    rcases le_total 0 t with a|a
    · rw [min_eq_left a] at h
      have m : MonotoneOn f (Set.Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc ..)
          (fun x hx => (der x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx => (der x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt)
          (by
            intro x hx
            have b : x ∈ Set.Icc 0 t := interior_subset hx
            have l : -(1/2) ≤ x := by linarith [b.1]
            rw [(der x l).deriv]
            apply nonneg_of_mul_nonneg_right _ (by linarith : 0 < 1+x)
            rw [idg _ l]
            exact mul_nonneg b.1 (by nlinarith [b.1]))
      exact m ⟨le_rfl,a⟩ ⟨a,le_rfl⟩ a
    rw [min_eq_right a] at h
    have m : AntitoneOn f (Set.Icc t 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc ..)
        (fun x hx => (der x (ht.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (der x (ht.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt)
        (by
          intro x hx
          have b : x ∈ Set.Icc t 0 := interior_subset hx
          have l := ht.trans b.1
          rw [(der x l).deriv]
          apply nonpos_of_mul_nonpos_right _ (by linarith : 0 < 1+x)
          rw [idg _ l]
          exact mul_nonpos_of_nonpos_of_nonneg b.2 (by nlinarith [b.1]))
    exact m ⟨le_rfl,a⟩ ⟨a,le_rfl⟩ a
  simp only [f,add_zero,log_one,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero] at out
  linarith

variable {V : Type} [DecidableEq V] {A B C S : Finset V} {p x z w : V → ℝ}

omit [DecidableEq V] in
lemma log_diff (s : B ⊆ C) (ch : Dep.Change C B z w) (hz : Pos z) (hw : Pos w) :
    cost C p z - cost C p w = ∑ i ∈ B, p i * log (w i / z i) := by
  have id : cost C p z - cost C p w =
      ∑ i ∈ C, p i * log (w i / z i) := by
    unfold cost
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [log_div (hw i).ne' (hz i).ne']
    ring
  rw [id]
  exact (sum_subset s (fun i hi n => by simp [ch i hi n,(hw i).ne'])).symm

namespace Dep
variable (D : Dep V)

lemma multiply (cl : D.Clique B) (ne : B.Nonempty) (s : B ⊆ C)
    (hx : Pos x) (hz : D.MinAt C x z) (hw : Pos w) (ch : Change C B z w)
    (bal : ∑ i ∈ B, x i * (w i / z i) = ∑ i ∈ B, x i) : D.Good C w := by
  obtain ⟨a,K,k,ap,r⟩ := D.simplex cl ne s hz.2.1 hz.1
  let X := ∑ i ∈ B, x i
  have xp : 0 < X := hx.total ne
  let y := fun i => if i ∈ B then x i * K / (a i * X) else z i
  have hy : Pos y := by
    intro i
    unfold y
    split
    · have := ap i ‹_›; have := hx i; positivity
    exact hz.1 i
  have yc : Change C B z y := fun i _ n => (ite_eq_right n).symm
  have yg : D.Good C y := by
    apply (r _ hy yc).mpr
    have eq (i : V) (hi : i ∈ B) : y i * a i = x i * (K / X) := by
      simp only [y,ite_eq_left hi]
      have := ap i hi
      field_simp
    rw [sum_congr rfl eq,← sum_mul]
    change X * (K/X) ≤ K
    field_simp; exact le_rfl
  have l : 0 ≤ ∑ i ∈ B, x i * log (z i / y i) := by
    rw [← log_diff s (z:=y) (w:=z) (fun i hi n => (yc i hi n).symm) hy hz.1]
    exact sub_nonneg.mpr (hz.2.2 y hy yg)
  have zg := (r z hz.1 fun _ _ _ => rfl).mp hz.2.1
  have id (i : V) (hi : i ∈ B) : x i * (z i / y i) = z i * a i * (X/K) := by
    simp only [y,ite_eq_left hi]
    have := ap i hi
    have := hx i
    field_simp
  have eq : ∀ i ∈ B, z i = y i := by
    by_contra! n
    obtain ⟨i,hi,no⟩ := n
    have lt : ∑ j ∈ B, x j * log (z j / y j) < ∑ j ∈ B, x j * (z j / y j - 1) :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (hz.1 j) (hy j))) (hx j).le)
        ⟨i,hi,mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hz.1 i) (hy i))
          (mt (div_eq_one_iff_eq (hy i).ne').mp no)) (hx i)⟩
    simp only [mul_sub,mul_one,sum_sub_distrib] at lt
    rw [sum_congr rfl id,← sum_mul] at lt
    have h := mul_le_mul_of_nonneg_right zg (div_pos xp k).le
    rw [mul_div_cancel₀ _ k.ne'] at h
    change _ ≤ ∑ i ∈ B, x i at h
    linarith
  apply (r w hw ch).mpr
  have e (i : V) (hi : i ∈ B) : w i * a i = x i * (w i / z i) * (K / X) := by
    rw [eq i hi]
    simp only [y,ite_eq_left hi]
    have := ap i hi
    have := hx i
    field_simp
  rw [sum_congr rfl e,← sum_mul,bal]
  change X * (K/X) ≤ K
  field_simp; exact le_rfl

variable [Fintype V]

omit [Fintype V] in
lemma tilt (cl : D.Clique B) (ne : B.Nonempty) (ab : A ⊆ B) (bc : B ⊆ C) (cs : C ⊆ S)
    (hp : Pos p) (hx : Pos x) (hz : D.MinAt S x z) {t c : ℝ} (hc : 0 < c) (ht : -(1/2) ≤ t) (small : 1 ≤ 2*c*(1+min 0 t)) :
    t * ((∑ i ∈ A, p i) - (∑ i ∈ A, x i) / (∑ i ∈ B, x i) * (∑ i ∈ B, p i)) -
      c*t^2 * (∑ i ∈ A, p i) ≤ cost C p z - D.L C p := by
  let r := (∑ i ∈ A, x i) / (∑ i ∈ B, x i)
  have xb := hx.total ne
  have rp : 0 ≤ r := div_nonneg (sum_nonneg fun i _ => (hx i).le) xb.le
  have rl : r ≤ 1 := (div_le_one xb).mpr (hx.sum_mono ab)
  have tp : 0 < 1+t := by linarith
  have dp : 0 < 1+t*r := by nlinarith
  let w := fun i => if i ∈ B then z i * ((if i ∈ A then 1+t else 1) / (1+t*r)) else z i
  have hw : Pos w := by
    intro i
    have := hz.1 i
    dsimp [w]
    split_ifs <;> positivity
  have ch : Change S B z w := fun _ _ n => (ite_eq_right n).symm
  have div (i : V) (hi : i ∈ B) : w i / z i = (if i ∈ A then 1+t else 1) / (1+t*r) := by
    simp only [w,ite_eq_left hi,mul_div_cancel_left₀ _ (hz.1 i).ne']
  have bal : ∑ i ∈ B, x i * (w i / z i) = ∑ i ∈ B, x i := by
    have eq (i : V) (hi : i ∈ B) :
        x i * (w i / z i) = (x i + (if i ∈ A then x i else 0) * t)/(1+t*r) := by
      rw [div i hi]; split <;> ring
    rw [sum_congr rfl eq]
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr ab]
    rw [← div_eq_mul_inv]
    rw [div_eq_iff dp.ne']
    unfold r
    field_simp
  have good := D.multiply cl ne (bc.trans cs) hx hz hw ch bal
  have up := D.L_le hp hw (show D.Good C w from fun Y s => good Y (s.trans cs))
  apply le_trans _ (sub_le_sub_left up (cost C p z))
  rw [log_diff bc (fun i hi => ch i (cs hi)) hz.1 hw]
  have eq (i : V) (hi : i ∈ B) : p i * log (w i / z i) =
      (if i ∈ A then p i else 0) * log (1+t) - p i * log (1+t*r) := by
    rw [div i hi]
    split
    · rw [log_div tp.ne' dp.ne']; ring
    rw [log_div one_ne_zero dp.ne',log_one]; ring
  rw [sum_congr rfl eq,sum_sub_distrib,← sum_mul,← sum_mul,sum_ite_mem,inter_eq_right.mpr ab]
  have a := mul_le_mul_of_nonneg_left (log_lower hc ht small) (sum_nonneg (s:=A) fun i _ => (hp i).le)
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos dp) (hp.total ne).le
  unfold r at *
  linarith only [a,b]

end Dep
end
end Half.Root
