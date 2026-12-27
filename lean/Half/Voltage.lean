import Half.Seed
import Half.Reply
namespace Half
open Finset Par
variable {V : Type} {d : ℕ} {F : Finset (Sym2 V)} {C : Finset V} {p : V → ℝ}

lemma median (C : Finset V) (y : V → ℝ) : ∃ a : ℝ,
    2*(C.filter (fun j => a < y j)).card ≤ C.card ∧
    2*(C.filter (fun j => y j < a)).card ≤ C.card := by
  classical
  rcases C.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0,by simp⟩
  let D := C.filter fun i => 2*(C.filter (fun j => y i < y j)).card ≤ C.card
  have dn : D.Nonempty := by
    obtain ⟨i,hi,h⟩ := exists_max_image C y ne
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [filter_eq_empty_iff.mpr (fun j hj => (h j hj).not_gt)]
    simp
  obtain ⟨i,hi,h⟩ := exists_min_image D y dn
  refine ⟨y i,(mem_filter.mp hi).2,?_⟩
  let L := C.filter fun j => y j < y i
  change 2*L.card ≤ C.card
  rcases L.eq_empty_or_nonempty with hL|hn
  · simp [hL]
  obtain ⟨k,hk,high⟩ := exists_max_image L y hn
  have lo : C.card < 2 * (C.filter fun j => y k < y j).card := by
    by_contra! he
    exact (mem_filter.mp hk).2.not_ge (h k (mem_filter.mpr ⟨(mem_filter.mp hk).1,he⟩))
  have sub : L ⊆ C.filter fun j => ¬ y k < y j :=
    fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, (high j hj).not_gt⟩
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s:=C) (fun j => y k < y j)
  omega

lemma energy_clip (hp : Pos p) (y : V → ℝ) (a : ℝ) :
    energy F p (fun i => max 0 (y i - a)) ≤ energy F p y := by
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hp.ce e)
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [sq_mk,sq_mk,sq_le_sq]
    simp only [max_def,abs_eq_max_neg]
    split_ifs <;> linarith

variable [Fintype V] [DecidableEq V]

theorem voltage (hd : 47 ≤ Real.log d) (b : Board d F) :
    Voltage F (eps d) (region d) := by
  rintro Y sub p hp C ⟨m,ex⟩ y en
  obtain ⟨a,hi,lo⟩ := median C y
  refine ⟨a,fun j hj => ?_⟩
  have low := (energy_sub hp y (internal_sub Y C)).trans en
  have hy : energy (internal Y C) p (fun i => -y i) ≤ 2/eps d := by
    refine le_trans (le_of_eq ?_) low
    apply sum_congr rfl
    intro e _
    induction e using Sym2.inductionOn
    simp only [sq_mk]
    ring
  rcases le_total a (y j) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have k := point hd hp (b.sub sub) ex ((energy_clip hp y a).trans low)
      (v:=j) (by simpa [support,max_eq_left_iff,sub_pos] using hi) hj
    rwa [max_eq_right (sub_nonneg.mpr h)] at k
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have k := point hd hp (b.sub sub) ex ((energy_clip hp (fun i => -y i) (-a)).trans hy)
      (v:=j) (by simpa [support,max_eq_left_iff,sub_pos] using lo) hj
    rwa [max_eq_right (by linarith : 0 ≤ -y j - -a),show -y j - -a = -(y j-a) by ring] at k

end Half
