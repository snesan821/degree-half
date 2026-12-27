import Half.Fresh
import Half.Size
namespace Half
open Finset Par
noncomputable section
variable {V : Type} {d m : ℕ} {F : Finset (Sym2 V)} {C S : Finset V}
  {p x : V → ℝ} {s : Ratios V}

def Cross (S : Finset V) (e : Sym2 V) :=
  (∃ i ∈ e, i ∈ S) ∧ (∃ j ∈ e, j ∉ S)

lemma cross_mk {i j : V} :
    Cross S s(i,j) ↔ (i ∈ S ∧ j ∉ S) ∨ (j ∈ S ∧ i ∉ S) := by
  simp only [Cross,Sym2.mem_iff]
  aesop

open Classical in
def cut (F : Finset (Sym2 V)) (p : V → ℝ) (S : Finset V) :=
  ∑ e ∈ F with Cross S e, ce p e

lemma cut_nn (hp : Pos p) (F : Finset (Sym2 V)) (S : Finset V) : 0 ≤ cut F p S := by
  classical
  apply sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | _ i j => exact le_min (hp i).le (hp j).le

structure Expanded (d : ℕ) (F : Finset (Sym2 V)) (p : V → ℝ) (C : Finset V) (m : ℕ) : Prop where
  size : C.card ≤ D d (m+1)
  small : ∀ i, 1 ≤ i → i ≤ m → ∀ S ⊆ C, S.card ≤ D d i →
    h d i * d * (∑ j ∈ S, p j) ≤ cut (internal F C) p S
  half : ∀ S ⊆ C, 2*S.card ≤ C.card →
    hs d m * d * (∑ j ∈ S, p j) ≤ cut (internal F C) p S
  single : 2 ≤ C.card → ∀ j ∈ C, eps d / 2 * d * p j ≤ cut (internal F C) p {j}

def region (d : ℕ) : Region V := fun F p C => ∃ m, Expanded d F p C m

namespace Rows
variable [DecidableEq V] (U : Rows V d)

def block (F : Finset (Sym2 V)) (C : Finset V) (p : V → ℝ) (m : ℕ) (s : Ratios V) (x : V → ℝ) :=
  fee d m C.card * (∑ j ∈ C, p j) + U.charge F C p m s x

def Stable (F : Finset (Sym2 V)) (C : Finset V) (p : V → ℝ) (m : ℕ) (s : Ratios V) (x : V → ℝ) :=
  ∀ S ⊆ C, S.Nonempty → ∀ k ≤ m, S.card ≤ D d (k+1) →
    U.block F C p m s x ≤ cut (internal F C) p S + U.block F S p k s p +
      U.block F (C \ S) p m s (restrict (C \ S) p x)

lemma split (hd : 47 ≤ Real.log d) (hp : Pos p) (ok : Feasible d C p s x)
    (st : U.Stable F C p m s x) (sub : S ⊆ C) {k : ℕ} (le : k ≤ m) (size : S.card ≤ D d (k+1))
    {z : ℝ} (save : S.Nonempty → z ≤ fee d m C.card - fee d k S.card - a d (k+1)*(2+A d (k+1))) :
    z * (∑ j ∈ S, p j) ≤ cut (internal F C) p S := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simpa using cut_nn hp (internal F C) ∅
  have cmp := st S sub ne k le size
  unfold block at cmp
  have h1 := mul_le_mul_of_nonneg_right (fee_mono (m:=m) hd
    (card_le_card (sdiff_subset : C \ S ⊆ C))) (sum_nonneg (s:=C \ S) fun j _ => (hp j).le)
  have h2 := mul_le_mul_of_nonneg_right (save ne) (hp.total ne).le
  have h3 := congrArg (fun t => fee d m C.card * t) (sum_sdiff sub (f:=p))
  linarith only [h1,h2,h3,cmp,U.split_charge (F:=F) hd hp ok ne sub le size]

/-- Lemma 6, including the possible change of depth when S = C. -/
theorem cuts (hd : 47 ≤ Real.log d) (hp : Pos p) (ok : Feasible d C p s x)
    (size : C.card ≤ D d (m+1)) (st : U.Stable F C p m s x) : Expanded d F p C m := by
  refine ⟨size,?_,?_,?_⟩
  · rintro (_|k) hi le S sub sz
    · omega
    exact U.split hd hp ok st sub (by omega : k ≤ m) sz (fun _ =>
      fee_local hd le sz (card_le_card sub))
  · intro S sub half
    exact U.split hd hp ok st sub le_rfl ((card_le_card sub).trans size) (fun ne =>
      fee_global hd ne.card_pos half)
  intro n j hj
  have sz : ({j} : Finset V).card ≤ D d (0+1) := by rw [card_singleton]; exact D_pos _ _
  simpa using U.split hd hp ok st (singleton_subset_iff.mpr hj) (Nat.zero_le m) sz
    (z:=eps d / 2 * d) (fun _ => by rw [card_singleton]; exact fee_single hd n)

end Rows
end
end Half
