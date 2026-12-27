import Half.Accuracy

namespace Half
open Finset Par Real
noncomputable section
variable {V : Type} [DecidableEq V] {d m : ℕ} {F : Finset (Sym2 V)} {C S : Finset V}
  {p x y : V → ℝ} {s : Ratios V}

omit [DecidableEq V] in
lemma Pos.sum_mono (hp : Pos p) (sub : S ⊆ C) : ∑ j ∈ S, p j ≤ ∑ j ∈ C, p j :=
  sum_le_sum_of_subset_of_nonneg sub fun j _ _ => (hp j).le

omit [DecidableEq V] in
lemma terminal_nn (hd : 47 ≤ log d) (hp : Pos p) (ok : Feasible d C p s x)
    {j : V} (hj : j ∈ C) : 0 ≤ terminal (a d (m+1)) (p j) (∑ k ∈ C, p k) (x j) := by
  have hx := ok.2 j hj
  have h := log_nonpos (div_nonneg hx.1.le (hp.total ⟨j,hj⟩).le)
    ((div_le_one (hp.total ⟨j,hj⟩)).mpr hx.2)
  exact mul_nonneg (a_pos hd _).le (sub_nonneg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (hp j).le h).trans hx.1.le))

def restrict (S : Finset V) (p x : V → ℝ) (j : V) := min (x j) (∑ k ∈ S, p k)

omit [DecidableEq V] in
lemma Feasible.restrict_to (ok : Feasible d C p s x) (hp : Pos p) (sub : S ⊆ C) :
    Feasible d S p s (restrict S p x) :=
  ⟨ok.1,fun j hj => ⟨lt_min (ok.2 j (sub hj)).1 (hp.total ⟨j,hj⟩), min_le_right _ _⟩⟩

omit [DecidableEq V] in
lemma terms_restrict (hd : 47 ≤ log d) (hp : Pos p) (ok : Feasible d C p s x)
    (sub : S ⊆ C) : terms d m S p (restrict S p x) ≤ terms d m C p x := by
  unfold terms
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · apply sum_le_sum
    intro j hj
    have hx := ok.2 j (sub hj)
    have hS := hp.total ⟨j,hj⟩
    have hC := hp.total ⟨j,sub hj⟩
    have r : x j / (∑ k ∈ C, p k) ≤ restrict S p x j / (∑ k ∈ S, p k) := by
      unfold restrict
      rcases le_total (x j) (∑ k ∈ S, p k) with h|h
      · rw [min_eq_left h]
        exact div_le_div_of_nonneg_left hx.1.le hS (hp.sum_mono sub)
      rw [min_eq_right h, div_self hS.ne']
      exact (div_le_one hC).mpr hx.2
    exact mul_le_mul_of_nonneg_left (sub_le_sub (min_le_left _ _)
      (mul_le_mul_of_nonneg_left (log_le_log (div_pos hx.1 hC) r) (hp j).le)) (a_pos hd _).le
  exact fun _ hj _ => terminal_nn hd hp ok hj

namespace Rows
variable (U : Rows V d)

lemma rate_nn (hd : 47 ≤ log d) (hp : Pos p) (ok : Valid d s)
    {i : ℕ} (hi : 1 ≤ i) (j : V) :
    0 ≤ ratio (b d i) (p j) (U.mass C p i j) (G d i) (s i j) :=
  mul_nonneg (b_pos hd _).le (add_nonneg (mul_nonneg (hp j).le
    (log_nonneg ((one_le_div (G_pos _ _)).mpr (ok i hi j))))
    (div_nonneg (U.mass_nn (fun k _ => (hp k).le) _ _) (ok.pos hi j).le))

lemma rates_nn (hd : 47 ≤ log d) (hp : Pos p) (ok : Valid d s) :
    0 ≤ U.rates C p s m :=
  sum_nonneg fun _ hi => sum_nonneg fun j _ => U.rate_nn hd hp ok (mem_Icc.mp hi).1 j

lemma mass_restrict (sub : S ⊆ C) (hy : ∀ j ∈ C, 0 ≤ y j) (h : ∀ j ∈ S, x j ≤ y j)
    (i : ℕ) (v : V) : U.mass S x i v ≤ U.mass C y i v :=
  (U.mass_mono h _ _).trans (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_right sub)
    fun j hj _ => hy j (mem_inter.mp hj).1)

lemma rates_split (hd : 47 ≤ log d) (hp : Pos p) (ok : Valid d s) (sub : S ⊆ C)
    {k : ℕ} (le : k ≤ m) :
    U.rates S p s k + U.rates (C \ S) p s m ≤ U.rates C p s m := by
  have change : U.rates S p s k ≤ U.rates S p s m :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right le) fun i hi _ =>
      sum_nonneg fun j _ => U.rate_nn hd hp ok (mem_Icc.mp hi).1 j
  apply (add_le_add_left change _).trans
  unfold rates
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := (mem_Icc.mp hi).1
  have mono (T : Finset V) (st : T ⊆ C) (j : V) :
      ratio (b d i) (p j) (U.mass T p i j) (G d i) (s i j) ≤
      ratio (b d i) (p j) (U.mass C p i j) (G d i) (s i j) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right
      (U.mass_restrict st (fun j _ => (hp j).le) (fun _ _ => le_rfl) i j)
      (ok.pos hi' j).le) _) (b_pos hd _).le
  exact (add_le_add (sum_le_sum fun j _ => mono _ sub j)
    (sum_le_sum fun j _ => mono _ sdiff_subset j)).trans_eq ((add_comm _ _).trans (sum_sdiff sub))

lemma forecast_nn (ok : Valid d s) (hx : ∀ j ∈ C, 0 ≤ x j) (m : ℕ) (j : V) (hj : j ∈ C) :
    0 ≤ U.forecast C s m x j := by
  induction m generalizing x with
  | zero => exact hx j hj
  | succ m ih =>
    rw [forecast]
    exact ih fun k _ => div_nonneg (U.mass_nn hx _ _) (ok.pos (by omega) k).le

lemma forecast_restrict (ok : Valid d s) (sub : S ⊆ C)
    (hy : ∀ j ∈ C, 0 ≤ y j) (h : ∀ j ∈ S, x j ≤ y j)
    (m : ℕ) (j : V) (hj : j ∈ S) : U.forecast S s m x j ≤ U.forecast C s m y j := by
  induction m generalizing x y with
  | zero => exact h j hj
  | succ m ih =>
    rw [forecast,forecast]
    exact ih (fun k _ => div_nonneg (U.mass_nn hy _ _) (ok.pos (by omega) k).le)
      (fun k _ => div_le_div_of_nonneg_right (U.mass_restrict sub hy h _ _) (ok.pos (by omega) k).le)

lemma top_restrict (ok : Valid d s) (sub : S ⊆ C)
    (hy : ∀ j ∈ C, 0 ≤ y j) (h : ∀ j ∈ S, x j ≤ y j) (m : ℕ) :
    U.top F S s m x ≤ U.top F C s m y := by
  refine peak_le (peak_spec _ _).1 fun e => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro he
    obtain ⟨hf,hc⟩ := mem_internal.mp he
    exact (add_le_add (U.forecast_restrict ok sub hy h m i (hc i (by simp)))
      (U.forecast_restrict ok sub hy h m j (hc j (by simp)))).trans
      ((peak_spec _ _).2 s(i,j) (mem_internal.mpr ⟨hf,fun k hk => sub (hc k hk)⟩))

end Rows
end
end Half
