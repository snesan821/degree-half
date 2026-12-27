import Half.Transfer
import Half.Scales
import Half.Window

namespace Half
open Finset Par
noncomputable section
variable {V : Type} [DecidableEq V] {d : ℕ} {F : Finset (Sym2 V)} {C : Finset V}

open Classical in
def internal (F : Finset (Sym2 V)) (C : Finset V) := F.filter (Inside C)

omit [DecidableEq V] in
@[simp] lemma mem_internal {e : Sym2 V} : e ∈ internal F C ↔ e ∈ F ∧ Inside C e :=
  by classical exact mem_filter

open Classical in
def peak (F : Finset (Sym2 V)) (x : V → ℝ) :=
  (insert (0 : ℝ) (F.image (pe x))).max' (insert_nonempty _ _)

omit [DecidableEq V] in
lemma peak_spec (F : Finset (Sym2 V)) (x : V → ℝ) :
    0 ≤ peak F x ∧ ∀ e ∈ F, pe x e ≤ peak F x := by
  classical
  exact ⟨le_max' _ _ (mem_insert_self _ _),fun e he =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (pe x) he))⟩

omit [DecidableEq V] in
lemma peak_le {x : V → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ e ∈ F, pe x e ≤ r) :
    peak F x ≤ r := by
  classical
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact h e he

omit [DecidableEq V] in
lemma peak_shift {x y : V → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ C, y i ≤ x i + r) :
    peak (internal F C) y ≤ peak (internal F C) x + 2*r := by
  refine peak_le (add_nonneg (peak_spec _ _).1 (by positivity)) fun e => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro he
    have k := (mem_internal.mp he).2
    have b := (peak_spec _ x).2 _ he
    rw [pe_mk] at b ⊢
    linarith [h i (k i (by simp)),h j (k j (by simp))]

/-- The rows are fixed throughout play, even across a split. -/
structure Rows (V : Type) (d : ℕ) where
  U : ℕ → V → Finset V
  size : ∀ i, 1 ≤ i → ∀ v, (U i v).card ≤ D d i
  floorG : ∀ i, 1 ≤ i → 1 ≤ G d i
  pos : 0 < eps d
  small : eps d ≤ 1

abbrev Ratios (V : Type) := ℕ → V → ℝ
def Valid (d : ℕ) (s : Ratios V) := ∀ i, 1 ≤ i → ∀ v, G d i ≤ s i v

omit [DecidableEq V] in
lemma Valid.pos {s : Ratios V} (hs : Valid d s) {i : ℕ} (hi : 1 ≤ i) (v : V) :
    0 < s i v := (Real.exp_pos _).trans_le (hs i hi v)

lemma Lnn (d i : ℕ) : 0 ≤ L d i := by unfold L G; positivity

namespace Rows
variable (U : Rows V d) {s : Ratios V} {x y : V → ℝ} {m : ℕ}

def mass (C : Finset V) (x : V → ℝ) (i : ℕ) (v : V) :=
  ∑ j ∈ C ∩ U.U i v, x j

def step (C : Finset V) (s : Ratios V) (i : ℕ) (x : V → ℝ) (v : V) :=
  U.mass C x i v / s i v

/-- Propagate the supplied level m+1 values back to level one. -/
def forecast (C : Finset V) (s : Ratios V) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, x => x
  | m+1, x => forecast C s m (U.step C s (m+1) x)

lemma mass_mono (h : ∀ i ∈ C, x i ≤ y i) (i : ℕ) (v : V) :
    U.mass C x i v ≤ U.mass C y i v :=
  sum_le_sum fun _ hj => h _ (mem_inter.mp hj).1

lemma mass_nn (h : ∀ i ∈ C, 0 ≤ x i) (i : ℕ) (v : V) : 0 ≤ U.mass C x i v :=
  sum_nonneg fun _ hj => h _ (mem_inter.mp hj).1

lemma row_shift (hs : Valid d s) {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ C, y j ≤ x j + r)
    {i : ℕ} (hi : 1 ≤ i) (v : V) :
    U.step C s i y v ≤ U.step C s i x v + D d i * r := by
  have le : U.mass C y i v - U.mass C x i v ≤ D d i * r := by
    unfold mass
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _j ∈ C ∩ U.U i v, r :=
        sum_le_sum fun j hj => sub_le_iff_le_add'.mpr (h j (mem_inter.mp hj).1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (card_le_card inter_subset_right).trans (U.size i hi v)) hr
  rw [← sub_le_iff_le_add',step,step,← sub_div,div_le_iff₀ (hs.pos hi v)]
  exact le.trans (le_mul_of_one_le_right (by positivity) ((U.floorG i hi).trans (hs i hi v)))

lemma uniform (hs : Valid d s) {r : ℝ} (hr : 0 ≤ r) (h : ∀ j ∈ C, y j ≤ x j + r)
    (m : ℕ) (v : V) (hv : v ∈ C) :
    U.forecast C s m y v ≤ U.forecast C s m x v + (∏ i ∈ Icc 1 m, (D d i : ℝ))*r := by
  induction m generalizing x y r with
  | zero => simpa [forecast] using h v hv
  | succ m ih =>
    rw [forecast,forecast,prod_Icc_succ_top (by omega),mul_assoc]
    exact ih (by positivity) (fun j _ => U.row_shift hs hr h (by omega) j)

def change (C : Finset V) (x y : V → ℝ) := ∑ j ∈ C, max 0 (y j - x j)

/-- A single-column bound on the first step, followed by row bounds.
    Allows several simultaneous changes and takes only their positive parts. -/
lemma influence (hs : Valid d s) (m : ℕ) (x y : V → ℝ) (v : V) (hv : v ∈ C) :
    U.forecast C s m y v ≤ U.forecast C s m x v + L d (m+1)*change C x y := by
  have nn : 0 ≤ change C x y := sum_nonneg fun _ _ => le_max_left _ _
  cases m with
  | zero =>
    have le : y v - x v ≤ change C x y :=
      (le_max_right _ _).trans (single_le_sum (f:=fun j => max 0 (y j - x j))
        (fun _ _ => le_max_left _ _) hv)
    simpa [forecast,L,G,g,h,r] using sub_le_iff_le_add'.mp le
  | succ m =>
    rw [forecast,forecast,L,show m+1+1-2=m by omega,Nat.add_sub_cancel,div_mul_eq_mul_div, mul_div_assoc]
    apply U.uniform hs (div_nonneg nn (Real.exp_pos _).le) _ _ _ hv
    intro j _
    rw [← sub_le_iff_le_add',step,step,← sub_div]
    apply le_trans _ (div_le_div_of_nonneg_left nn (Real.exp_pos _) (hs _ (by omega) j))
    apply div_le_div_of_nonneg_right _ (hs.pos (by omega) j).le
    unfold mass change
    rw [← sum_sub_distrib]
    exact (sum_le_sum fun k _ => le_max_right (0:ℝ) (y k-x k)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => le_max_left _ _)

def top (F : Finset (Sym2 V)) (C : Finset V) (s : Ratios V) (m : ℕ) (x : V → ℝ) :=
  peak (internal F C) (U.forecast C s m x)

lemma top_shift (hs : Valid d s) (m : ℕ) (x y : V → ℝ) :
    U.top F C s m y ≤ U.top F C s m x + ∑ j ∈ C, 2*L d (m+1)*max 0 (y j - x j) := by
  rw [← mul_sum,mul_assoc]
  apply peak_shift _ (U.influence hs m x y)
  exact mul_nonneg (Lnn _ _) (sum_nonneg fun _ _ => le_max_left _ _)

end Rows
end
end Half
