import Half.LargeRank

/-! Covering codes. A board with `d` labels at every vertex on which Maker forces a lead of
`d - 2R`, where `R` is the covering radius of the code that serves as the vertex set.
The full cube (`R = 0`) is the example of `LargeRank`. -/
namespace Half.Root
open Finset
variable {d : ℕ}

/-- The label `(i,b)` on the code `C`: all code words with entry `b` at position `i`. -/
def cface (C : Finset (Fin d → Bool)) (a : Fin d × Bool) : Finset (Fin d → Bool) :=
  C.filter fun x => x a.1 = a.2

lemma cface_degree (C : Finset (Fin d → Bool)) {x : Fin d → Bool} (hx : x ∈ C) :
    degree (cface C) univ x = d := by
  have h : univ.filter (fun a => x ∈ cface C a) = univ.image (fun i => (i,x i)) := by
    ext ⟨i,b⟩
    simp [cface,hx]
  rw [degree,h,card_image_of_injective _ (by intro i j e; exact congrArg Prod.fst e)]
  simp

lemma cface_outside (C : Finset (Fin d → Bool)) {x : Fin d → Bool} (hx : x ∉ C)
    (S : Finset (Fin d × Bool)) : degree (cface C) S x = 0 := by
  simp [degree,cface,hx]

/-- Maker answers every label of Breaker by its mate. At the end the word `y` of the labels
that Breaker does not own is within `R` of a code word `c`, and Breaker owns at most `R`
labels at `c`. -/
theorem cover_force (C : Finset (Fin d → Bool)) (R : ℕ)
    (cover : ∀ y : Fin d → Bool, ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R) :
    Forces (fun M B => ∃ c ∈ C, degree (cface C) M c + degree (cface C) B c = d ∧
      degree (cface C) B c ≤ R) univ ∅ ∅ := by
  refine (determined _ _ _ _).resolve_right fun h => ?_
  let mate := fun a : Fin d × Bool => (a.1,!a.2)
  obtain ⟨M,B,pos,no,safe⟩ := paired h mate
    (by intro a; simp [mate]) (by rintro ⟨i,b⟩; simp [mate])
  let y : Fin d → Bool := fun i => decide ((i,false) ∈ B)
  have avoid : ∀ i, (i,y i) ∉ B := by
    intro i hi
    by_cases k : (i,false) ∈ B
    · have yi : y i = true := by simp [y,k]
      rw [yi] at hi
      have bad := safe (i,true) hi
      simp [mate] at bad
      exact bad k
    · have yi : y i = false := by simp [y,k]
      rw [yi] at hi
      exact k hi
  obtain ⟨c,hc,near⟩ := cover y
  have few : degree (cface C) B c ≤ R := by
    refine le_trans ?_ near
    unfold degree
    apply card_le_card_of_injOn (fun a => a.1)
    · intro a ha
      obtain ⟨aB,ac⟩ := mem_filter.mp ha
      have ca : c a.1 = a.2 := (mem_filter.mp ac).2
      refine mem_filter.mpr ⟨mem_univ _,fun e => avoid a.1 ?_⟩
      rw [e,ca]
      exact aB
    · intro a ha b hb e
      have ca : c a.1 = a.2 := (mem_filter.mp (mem_filter.mp ha).2).2
      have cb : c b.1 = b.2 := (mem_filter.mp (mem_filter.mp hb).2).2
      have e' : a.1 = b.1 := e
      exact Prod.ext e' (by rw [← ca,← cb,e'])
  have sum := pos.split (H:=cface C) c
  rw [cface_degree C hc] at sum
  exact no rfl ⟨c,hc,sum,few⟩

end Half.Root
