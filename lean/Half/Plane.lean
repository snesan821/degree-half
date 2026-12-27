import Half.Expo
import Mathlib.Algebra.Field.ZMod

/-! The affine plane over `ZMod p` as a board. The labels are the points and the vertices are
the lines. Every line has `p` points, every point lies on `p + 1` lines, and two points lie on
at most one common line. -/
namespace Half.Root.Plane
open Finset
variable (p : ℕ) [hp : Fact p.Prime]

instance neZero : NeZero p := ⟨hp.out.ne_zero⟩

/-- The lines: `y = m x + b` is `Sum.inl (m,b)` and `x = c` is `Sum.inr c`. -/
abbrev Line := (ZMod p × ZMod p) ⊕ ZMod p

/-- The lines through the point `a = (x,y)`. -/
def through (a : ZMod p × ZMod p) : Finset (Line p) :=
  (univ.image fun m : ZMod p => (Sum.inl (m,a.2 - m * a.1) : Line p)) ∪ {Sum.inr a.1}

lemma mem_inl (a : ZMod p × ZMod p) (m b : ZMod p) :
    (Sum.inl (m,b) : Line p) ∈ through p a ↔ a.2 - m * a.1 = b := by
  unfold through
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨m',-,e⟩ := mem_image.mp h
      have e' := Sum.inl.inj e
      have e1 : m' = m := congrArg Prod.fst e'
      have e2 : a.2 - m' * a.1 = b := congrArg Prod.snd e'
      rw [← e1]
      exact e2
    · simp at h
  · intro h
    exact mem_union_left _ (mem_image.mpr ⟨m,mem_univ _,by rw [h]⟩)

lemma mem_inr (a : ZMod p × ZMod p) (c : ZMod p) :
    (Sum.inr c : Line p) ∈ through p a ↔ a.1 = c := by
  unfold through
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨m',-,e⟩ := mem_image.mp h
      simp at e
    · exact (Sum.inr.inj (mem_singleton.mp h)).symm
  · intro h
    exact mem_union_right _ (mem_singleton.mpr (by rw [h]))

lemma card_through (a : ZMod p × ZMod p) : (through p a).card = p + 1 := by
  unfold through
  rw [card_union_of_disjoint,card_image_of_injective,card_univ,ZMod.card,card_singleton]
  · intro m m' e
    exact congrArg Prod.fst (Sum.inl.inj e)
  · refine disjoint_left.mpr fun v hv hs => ?_
    obtain ⟨m,-,rfl⟩ := mem_image.mp hv
    simp at hs

lemma degree_line (v : Line p) : degree (through p) univ v = p := by
  rcases v with ⟨m,b⟩|c
  · have e : univ.filter (fun a : ZMod p × ZMod p => (Sum.inl (m,b) : Line p) ∈ through p a) =
        univ.image (fun x : ZMod p => (x,m * x + b)) := by
      ext ⟨x,y⟩
      simp only [mem_filter,mem_univ,true_and,mem_image,mem_inl,Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨x,rfl,by rw [← h]; ring⟩
      · rintro ⟨x',rfl,h⟩
        rw [← h]; ring
    rw [degree,e,card_image_of_injective _ fun x x' k => congrArg Prod.fst k,card_univ,ZMod.card]
  · have e : univ.filter (fun a : ZMod p × ZMod p => (Sum.inr c : Line p) ∈ through p a) =
        univ.image (fun y : ZMod p => (c,y)) := by
      ext ⟨x,y⟩
      simp only [mem_filter,mem_univ,true_and,mem_image,mem_inr,Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨y,h.symm,rfl⟩
      · rintro ⟨y',h,-⟩
        exact h.symm
    rw [degree,e,card_image_of_injective _ fun y y' k => congrArg Prod.snd k,card_univ,ZMod.card]

lemma common (a a' : ZMod p × ZMod p) (ne : a ≠ a') :
    (through p a ∩ through p a').card ≤ 1 := by
  refine card_le_one.mpr fun u hu v hv => ?_
  obtain ⟨u1,u2⟩ := mem_inter.mp hu
  obtain ⟨v1,v2⟩ := mem_inter.mp hv
  rcases u with ⟨m,b⟩|c <;> rcases v with ⟨m',b'⟩|c'
  · rw [mem_inl] at u1 u2 v1 v2
    have k : (m - m') * (a.1 - a'.1) = 0 := by linear_combination u2 - u1 + v1 - v2
    rcases mul_eq_zero.mp k with k|k
    · have mm : m = m' := sub_eq_zero.mp k
      subst mm
      rw [← u1,← v1]
    · have x : a.1 = a'.1 := sub_eq_zero.mp k
      have y : a.2 = a'.2 := by linear_combination u1 - u2 + m * x
      exact absurd (Prod.ext x y) ne
  · rw [mem_inl] at u1 u2
    rw [mem_inr] at v1 v2
    have x : a.1 = a'.1 := v1.trans v2.symm
    have y : a.2 = a'.2 := by linear_combination u1 - u2 + m * x
    exact absurd (Prod.ext x y) ne
  · rw [mem_inr] at u1 u2
    rw [mem_inl] at v1 v2
    have x : a.1 = a'.1 := u1.trans u2.symm
    have y : a.2 = a'.2 := by linear_combination v1 - v2 + m' * x
    exact absurd (Prod.ext x y) ne
  · rw [mem_inr] at u1 v1
    rw [← u1,← v1]

/-- Beck's bound on the affine plane of order `p`. -/
theorem plane_no_keep (k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (key : (1+ε)^k * (ε^2 * p / (2*(p+1)) + (1-ε^2)^((p-k)/2)) < 1) :
    ¬ Keeps (fun _ M B => ∀ v, (degree (through p) M v : ℝ) - degree (through p) B v ≤ k)
      univ ∅ ∅ := by
  have : Nonempty (Line p) := ⟨Sum.inr 0⟩
  refine Expo.no_keep p (p+1) 1 k ε h0 h1 (through p) univ (degree_line p)
    (fun e _ => (card_through p e).ge) (fun e _ f _ ne => common p e f ne) (by omega) ?_
  push_cast
  simpa using key

end Half.Root.Plane
