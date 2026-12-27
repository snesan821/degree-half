import Half.LogRank
import Mathlib.Algebra.Field.ZMod

/-! Nets. The labels are the points of the affine plane over `ZMod p`, the vertices are the
lines `y = m x + b` whose slope `m` lies in a given set `S`. Every line has `p` points, every
point lies on `|S|` of these lines, and two points lie on at most one common line. For two
slopes this is the row-column game. -/
namespace Half.Root.Net
open Finset
variable (p : ℕ) [hp : Fact p.Prime] (S : Finset (ZMod p))

instance neZero : NeZero p := ⟨hp.out.ne_zero⟩

/-- The line `y = m x + b` is the pair `(m,b)`. -/
abbrev Line := {m : ZMod p // m ∈ S} × ZMod p

/-- The lines through the point `a = (x,y)`. -/
def through (a : ZMod p × ZMod p) : Finset (Line p S) :=
  univ.image fun m : {m : ZMod p // m ∈ S} => ((m,a.2 - m.1 * a.1) : Line p S)

lemma mem_through (a : ZMod p × ZMod p) (l : Line p S) :
    l ∈ through p S a ↔ a.2 - l.1.1 * a.1 = l.2 := by
  unfold through
  constructor
  · intro h
    obtain ⟨m,-,e⟩ := mem_image.mp h
    rw [← e]
  · intro h
    exact mem_image.mpr ⟨l.1,mem_univ _,by rw [h]⟩

lemma card_through (a : ZMod p × ZMod p) : (through p S a).card = S.card := by
  unfold through
  rw [card_image_of_injective _ fun m m' e => congrArg Prod.fst e,card_univ,Fintype.card_coe]

lemma degree_line (v : Line p S) : degree (through p S) univ v = p := by
  have e : univ.filter (fun a : ZMod p × ZMod p => v ∈ through p S a) =
      univ.image (fun x : ZMod p => (x,v.1.1 * x + v.2)) := by
    ext ⟨x,y⟩
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_through,Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨x,rfl,by rw [← h]; ring⟩
    · rintro ⟨x',rfl,h⟩
      rw [← h]; ring
  rw [degree,e,card_image_of_injective _ fun x x' k => congrArg Prod.fst k,card_univ,ZMod.card]

lemma common (a a' : ZMod p × ZMod p) (ne : a ≠ a') :
    (through p S a ∩ through p S a').card ≤ 1 := by
  refine card_le_one.mpr fun u hu v hv => ?_
  obtain ⟨u1,u2⟩ := mem_inter.mp hu
  obtain ⟨v1,v2⟩ := mem_inter.mp hv
  rw [mem_through] at u1 u2 v1 v2
  have k : (u.1.1 - v.1.1) * (a.1 - a'.1) = 0 := by linear_combination u2 - u1 + v1 - v2
  rcases mul_eq_zero.mp k with k|k
  · have mm : u.1.1 = v.1.1 := sub_eq_zero.mp k
    have m2 : u.1 = v.1 := Subtype.ext mm
    refine Prod.ext m2 ?_
    rw [← u1,← v1,mm]
  · have x : a.1 = a'.1 := sub_eq_zero.mp k
    have y : a.2 = a'.2 := by linear_combination u1 - u2 + u.1.1 * x
    exact absurd (Prod.ext x y) ne

/-- Beck's bound on a net, with free parameters. -/
theorem net_no_keep (hS : 0 < S.card) (k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1)
    (key : (1+ε)^k * (ε^2 * p / (2*S.card) + (1-ε^2)^((p-k)/2)) < 1) :
    ¬ Keeps (fun _ M B => ∀ v, (degree (through p S) M v : ℝ) - degree (through p S) B v ≤ k)
      univ ∅ ∅ := by
  obtain ⟨m,hm⟩ := card_pos.mp hS
  have : Nonempty (Line p S) := ⟨(⟨m,hm⟩,0)⟩
  refine Expo.no_keep p S.card 1 k ε h0 h1 (through p S) univ (degree_line p S)
    (fun e _ => (card_through p S e).ge) (fun e _ f _ ne => common p S e f ne) hS ?_
  push_cast
  simpa using key

/-- Beck's bound on a net with many slopes, in explicit form. -/
theorem net_log (big : 200000 ≤ S.card) (small : Real.log S.card ≤ (p:ℝ) / 100) :
    ¬ Keeps (fun _ M B => ∀ v, (degree (through p S) M v : ℝ) - degree (through p S) B v ≤
      (⌊√(p * Real.log S.card) / 4⌋₊ : ℕ)) univ ∅ ∅ := by
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < S.card by omega)
  have : Nonempty (Line p S) := ⟨(⟨m,hm⟩,0)⟩
  exact Expo.no_keep_log p S.card big small (through p S) univ (degree_line p S)
    (fun e _ => (card_through p S e).ge) (fun e _ f _ ne => common p S e f ne)

end Half.Root.Net
