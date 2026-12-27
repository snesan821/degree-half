import Half.Initial

namespace Half
open Finset Par
noncomputable section
variable {V : Type} {d : ℕ} {F Y : Finset (Sym2 V)} {p q : V → ℝ} {c : ℝ}

def entropy (p : V → ℝ) (e : Sym2 V) :=
  Sym2.lift ⟨fun i j => H (p i) (p j),fun _ _ => by dsimp only [H]; rw [add_comm]; ring⟩ e

lemma ent_nn (hp : Pos p) (e : Sym2 V) : 0 ≤ entropy p e :=
  e.inductionOn fun i j => H_nonneg (hp i) (hp j)

lemma ent_le (hp : Pos p) (e : Sym2 V) : entropy p e ≤ pe p e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    exact (H_le (hp i) (hp j)).trans
      (mul_le_of_le_one_right (add_pos (hp i) (hp j)).le log2_high.le)

lemma ent_scale (hp : Pos p) (hc : 0 < c) (e : Sym2 V) :
    entropy (c • p) e = c * entropy p e :=
  e.inductionOn fun i j => H_smul hc (hp i) (hp j)

lemma ent_gap (hp : Pos p) (hq : Pos q) (F : Finset (Sym2 V)) :
    energy F (p+q) (share p q) ≤
      (∑ e ∈ F, entropy (p+q) e) - (∑ e ∈ F, entropy p e) - ∑ e ∈ F, entropy q e := by
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_le_sum fun e _ => e.inductionOn fun i j => H_gap (hp i) (hq i) (hp j) (hq j)

lemma rem_scale (F : Finset (Sym2 V)) (p : V → ℝ) (c : ℝ) (i : V) :
    remain F (c • p) i = c * remain F p i := by unfold remain; split <;> simp

lemma rem_plus (F : Finset (Sym2 V)) (p q : V → ℝ) (i : V) :
    remain F (p+q) i = remain F p i + remain F q i := by unfold remain; split <;> simp

lemma rem_nn (hp : Pos p) (F : Finset (Sym2 V)) (i : V) : 0 ≤ remain F p i := by
  unfold remain; split; exact (hp i).le; exact le_rfl

lemma rem_le (hp : Pos p) (F : Finset (Sym2 V)) (i : V) : remain F p i ≤ p i := by
  unfold remain; split; exact le_rfl; exact (hp i).le

lemma rem_mono (hp : Pos p) (sub : Y ⊆ F) (i : V) : remain Y p i ≤ remain F p i := by
  by_cases h : alive Y i
  · obtain ⟨e,he,k⟩ := id h
    simp [remain,h,show alive F i from ⟨e,sub he,k⟩]
  simpa [remain,h] using rem_nn hp F i

variable [DecidableEq V] [Fintype V]

lemma ends (hp : Pos p) (b : Board d F) {u v : V} (he : s(u,v) ∈ F) :
    let Y := F.erase s(u,v)
    pe p s(u,v) - (remain Y p u + remain Y p v) ≤
      (∑ i, remain F p i) - ∑ i, remain Y p i := by
  dsimp only
  have ne := mt Sym2.mk_isDiag_iff.mpr (b.1 _ he)
  have hu : alive F u := ⟨_,he,by simp⟩
  have hv : alive F v := ⟨_,he,by simp⟩
  rw [← sum_sub_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ {u,v})
    (fun i _ _ => sub_nonneg.mpr (rem_mono hp (erase_subset s(u,v) F) i)))
  rw [sum_pair ne,pe_mk,show remain F p u = p u by simp [remain,hu],
    show remain F p v = p v by simp [remain,hv]]
  exact le_of_eq (by ring)

end
end Half
