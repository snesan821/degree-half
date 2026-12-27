import Half.Agreement
namespace Half
open Finset
noncomputable section

abbrev Region (V : Type) := Finset (Sym2 V) → (V → ℝ) → Finset V → Prop
variable {V : Type} {p q : V → ℝ} {u v : V} {ε : ℝ}

def Inside (C : Finset V) (e : Sym2 V) := ∀ i ∈ e, i ∈ C

def Flat (ε : ℝ) (F : Finset (Sym2 V)) (p : V → ℝ) (C : Finset V) :=
  ∀ y : V → ℝ, energy F p y ≤ 2 / ε →
    ∃ a : ℝ, ∀ i ∈ C, min 1 (p i) * |y i - a| ≤ ε

lemma lower_energy (hq : Pos q) (F : Finset (Sym2 V)) (y : V → ℝ) :
    energy F p y ≤ energy F (p+q) y := by
  refine sum_le_sum fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    exact mul_le_mul_of_nonneg_right
      (min_le_min (le_add_of_nonneg_right (hq i).le) (le_add_of_nonneg_right (hq j).le))
      (sq_nonneg (y i - y j))

private lemma anchor (hp : 1/2 ≤ p u) (hq : Pos q) (he : 0 < ε) (ha : |p u - q u| ≤ ε)
    {a : ℝ} (h : min 1 (p u) * |share p q u - a| ≤ ε) : |a - 1/2| ≤ 3 * ε := by
  have h1 : |share p q u - 1/2| ≤ ε := by
    have hq' := hq u
    have he' : 1 ≤ 2 * (p u + q u) := by linarith
    have eq : share p q u - 1/2 = (p u - q u) / (2*(p u+q u)) := by
      unfold share
      have : 0 < p u + q u := by linarith
      field_simp
      ring
    rw [eq, abs_div, abs_of_pos (by linarith : 0 < 2 * (p u + q u)), div_le_iff₀ (by linarith)]
    exact ha.trans (le_mul_of_one_le_right he.le he')
  have h2 := mul_le_mul_of_nonneg_right (le_min (by norm_num : (1:ℝ)/2 ≤ 1) hp)
    (abs_nonneg (share p q u - a))
  linarith [abs_sub_le a (share p q u) (1/2), abs_sub_comm a (share p q u)]

private lemma clip (hp : Pos p) (hq : Pos q) (he : 0 < ε) {a : ℝ} (ha : |a - 1/2| ≤ 3*ε)
    (i : V) (h : min 1 (p i) * |share p q i - a| ≤ ε) : min 1 (p i) - 16*ε ≤ q i := by
  let m := min 1 (p i)
  have hm : 0 ≤ m := le_min zero_le_one (hp i).le
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmp : m ≤ p i := min_le_right _ _
  have hs : m * (share p q i - 1/2) ≤ 4*ε := by
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (share p q i - a)) hm
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) hm
    change m * _ ≤ ε at h
    linarith [mul_le_mul_of_nonneg_right hm1 he.le]
  change m - 16*ε ≤ q i
  rcases le_total (p i) (q i) with k|k
  · linarith
  have s := add_pos (hp i) (hq i)
  have eq : 2 * (p i + q i) * (m * (share p q i - 1/2)) = m * (p i - q i) := by
    unfold share
    field_simp
    ring
  have b := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(p i+q i))
  rw [eq] at b
  apply le_of_mul_le_mul_left _ (hp i)
  linarith [mul_le_mul_of_nonneg_left k he.le, mul_le_mul_of_nonneg_right hmp (hq i).le]

lemma transfer {C : Finset V} {F : Finset (Sym2 V)} {f : Sym2 V}
    (flat : Flat ε F p C) (he : 0 < ε) (hp : Pos p) (hq : Pos q)
    (hn : p u + p v = 1) (hu : u ∈ C) (hv : v ∈ C) (hf : Inside C f)
    (en : energy F (p+q) (share p q) ≤ 2 / ε) (au : |p u - q u| ≤ ε)
    (av : |p v - q v| ≤ ε) : min 1 (pe p f) - 32*ε ≤ pe q f := by
  obtain ⟨a,ha⟩ := flat _ ((lower_energy (p:=p) hq _ _).trans en)
  have close : |a - 1/2| ≤ 3*ε := by
    rcases le_total (1/2) (p u) with h|h
    · exact anchor h hq he au (ha u hu)
    · exact anchor (by linarith : 1/2 ≤ p v) hq he av (ha v hv)
  induction f using Sym2.inductionOn with
  | _ i j =>
    have hi := clip hp hq he close i (ha i (hf i (by simp)))
    have hj := clip hp hq he close j (ha j (hf j (by simp)))
    have h : min 1 (p i + p j) ≤ min 1 (p i) + min 1 (p j) := by
      have := hp i
      have := hp j
      simp only [min_le_iff]
      grind
    simp only [pe_mk]
    linarith

end
end Half
