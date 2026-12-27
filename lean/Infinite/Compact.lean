import Half.Graph

/-! The compactness step for infinite boards.

`E` and `V` may be infinite. `star v` is the finite set of labels at the vertex `v`.
A position consists of the two sets of labels taken by Maker and by Breaker.
`Safe S M B` says that Breaker can defend the finite set `S` of vertices when only the
labels at `S` are attacked. In this auxiliary game he may pass. -/

namespace Infinite
open Finset
open scoped Classical
noncomputable section
variable {V E : Type} {star : V → Finset E} {w : ℝ} {S T : Finset V} {M B M' B' : Set E}

/-- number of labels of `M` at `v` -/
def cnt (star : V → Finset E) (M : Set E) (v : V) : ℕ := ((star v).filter (· ∈ M)).card

def Touch (star : V → Finset E) (S : Finset V) (e : E) : Prop := ∃ v ∈ S, e ∈ star v

/-- the set `B` after the reply `r`, where `none` is a pass -/
def add (B : Set E) (r : Option E) : Set E := B ∪ {f | r = some f}

lemma mem_add {r : Option E} {f : E} : f ∈ add B r ↔ f ∈ B ∨ r = some f := Iff.rfl

inductive Safe (star : V → Finset E) (w : ℝ) (S : Finset V) : Set E → Set E → Prop
  | intro {M B : Set E}
      (now : ∀ v ∈ S, (cnt star M v : ℝ) - cnt star B v ≤ w)
      (r : E → Option E)
      (legal : ∀ e, Touch star S e → e ∉ M → e ∉ B → ∀ f, r e = some f → f ≠ e ∧ f ∉ M ∧ f ∉ B)
      (later : ∀ e, Touch star S e → e ∉ M → e ∉ B → Safe star w S (insert e M) (add B (r e))) :
      Safe star w S M B

lemma Safe.lead (h : Safe star w S M B) : ∀ v ∈ S, (cnt star M v : ℝ) - cnt star B v ≤ w := by
  cases h; assumption

/-- Only the labels at `S` matter, and labels given to Breaker in advance do not hurt him. -/
lemma Safe.mono (h : Safe star w S M B) : ∀ {M' B' : Set E},
    (∀ e, Touch star S e → (e ∈ M' ↔ e ∈ M)) → (∀ e, Touch star S e → e ∈ B → e ∈ B') →
    Safe star w S M' B' := by
  induction h with
  | @intro M B now r legal _ ih =>
    intro M' B' hm hb
    have free {e} (t : Touch star S e) (m : e ∉ M') (b : e ∉ B') : e ∉ M ∧ e ∉ B :=
      ⟨fun h => m ((hm e t).2 h), fun h => b (hb e t h)⟩
    refine .intro (fun v hv => ?_)
      (fun e => (r e).filter fun f => decide (Touch star S f ∧ f ∉ B')) ?_ ?_
    · have a : cnt star M' v = cnt star M v := by
        unfold cnt; congr 1; ext e
        simp only [mem_filter]
        exact and_congr_right fun he => hm e ⟨v, hv, he⟩
      have b : cnt star B v ≤ cnt star B' v := by
        apply card_le_card
        intro e he
        obtain ⟨x, y⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨x, hb e ⟨v, hv, x⟩ y⟩
      have b' : (cnt star B v : ℝ) ≤ cnt star B' v := by exact_mod_cast b
      rw [a]; linarith [now v hv]
    · intro e t m b f hf
      obtain ⟨hr, k⟩ := Option.filter_eq_some_iff.mp hf
      have k := of_decide_eq_true k
      obtain ⟨x, y, z⟩ := legal e t (free t m b).1 (free t m b).2 f hr
      exact ⟨x, fun h => y ((hm f k.1).1 h), k.2⟩
    · intro e t m b
      refine ih e t (free t m b).1 (free t m b).2 (fun f hf => ?_) (fun f hf k => ?_)
      · simp only [Set.mem_insert_iff, hm f hf]
      · rcases k with k | k
        · exact .inl (hb f hf k)
        · by_cases q : f ∈ B'
          · exact .inl q
          · exact .inr (Option.filter_eq_some_iff.mpr ⟨k, decide_eq_true ⟨hf, q⟩⟩)

/-- A defense of a larger set of vertices defends a smaller one. -/
lemma Safe.restrict (h : Safe star w T M B) (sub : S ⊆ T) : Safe star w S M B := by
  induction h with
  | intro now r legal _ ih =>
    have t {e} (h : Touch star S e) : Touch star T e := let ⟨v, a, b⟩ := h; ⟨v, sub a, b⟩
    exact .intro (fun v hv => now v (sub hv)) r (fun e h => legal e (t h)) (fun e h => ih e (t h))

/-- **Compactness.** If every finite set of vertices is safe and Maker takes a free label, then one
reply, possibly a pass, keeps every finite set of vertices safe. -/
theorem common (safe : ∀ S, Safe star w S M B) {e : E} (hm : e ∉ M) (hb : e ∉ B) :
    ∃ r : Option E, (∀ f, r = some f → f ≠ e ∧ f ∉ M ∧ f ∉ B) ∧
      ∀ S, Safe star w S (insert e M) (add B r) := by
  by_cases pass : ∀ S, Safe star w S (insert e M) (add B none)
  · exact ⟨none, by simp, pass⟩
  push Not at pass
  obtain ⟨S₀, bad⟩ := pass
  let Good (S : Finset V) (r : Option E) :=
    (∀ f, r = some f → f ≠ e ∧ f ∉ M ∧ f ∉ B) ∧ Safe star w S (insert e M) (add B r)
  have some_good (S : Finset V) : ∃ r, Good S r := by
    by_cases t : Touch star S e
    · cases safe S with
      | intro now r legal later => exact ⟨r e, legal e t hm hb, later e t hm hb⟩
    · refine ⟨none, by simp, (safe S).mono (fun f hf => ?_) fun f _ h => .inl h⟩
      have : f ≠ e := by rintro rfl; exact t hf
      simp [this]
  have down {S T : Finset V} (sub : S ⊆ T) {r} (h : Good T r) : Good S r := ⟨h.1, h.2.restrict sub⟩
  -- the replies that serve `S₀` lie at `S₀`
  let K : Finset (Option E) := (S₀.biUnion star).image some
  have inside {S : Finset V} (sub : S₀ ⊆ S) {r} (h : Good S r) : r ∈ K := by
    by_contra out
    apply bad
    refine (h.2.restrict sub).mono (fun _ _ => Iff.rfl) (fun f hf k => ?_)
    rcases k with k | k
    · exact .inl k
    · exact absurd (mem_image.mpr ⟨f, mem_biUnion.mpr hf, k.symm⟩) out
  let A (S : Finset V) : Finset (Option E) := K.filter (Good S)
  obtain ⟨T, hT, least⟩ : ∃ T, S₀ ⊆ T ∧ ∀ S, S₀ ⊆ S → (A T).card ≤ (A S).card := by
    have ne : ∃ n, ∃ T, S₀ ⊆ T ∧ (A T).card = n := ⟨_, S₀, Subset.rfl, rfl⟩
    obtain ⟨T, a, b⟩ := Nat.find_spec ne
    exact ⟨T, a, fun S hS => b ▸ Nat.find_min' ne ⟨S, hS, rfl⟩⟩
  obtain ⟨r, hr⟩ := some_good T
  refine ⟨r, hr.1, fun S => ?_⟩
  have sub : A (T ∪ S) ⊆ A T := fun x hx => by
    obtain ⟨a, b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨a, down subset_union_left b⟩
  have eq := eq_of_subset_of_card_le sub (least _ (hT.trans subset_union_left))
  have : r ∈ A (T ∪ S) := by rw [eq]; exact mem_filter.mpr ⟨inside hT hr, hr⟩
  exact (down subset_union_right (mem_filter.mp this).2).2

/-- **Limits.** A position is safe if on every finite set of labels it agrees with a safe one. -/
theorem closed (h : ∀ Y : Finset E, ∃ M' B' : Set E, (∀ S, Safe star w S M' B') ∧
    ∀ e ∈ Y, (e ∈ M' ↔ e ∈ M) ∧ (e ∈ B' ↔ e ∈ B)) (S : Finset V) : Safe star w S M B := by
  obtain ⟨M', B', s, k⟩ := h (S.biUnion star)
  exact (s S).mono (fun e t => (k e (mem_biUnion.mpr t)).1.symm)
    fun e t => (k e (mem_biUnion.mpr t)).2.1

/-- The finite theorem on the labels at `S` starts the induction. -/
lemma of_finite {H : E → Finset V} (mem : ∀ e v, e ∈ star v ↔ v ∈ H e) {F M B : Finset E}
    (h : Half.Keeps (fun _ M B => ∀ v ∈ S, Half.taken H M v - Half.taken H B v ≤ w) F M B)
    (cover : ∀ e, Touch star S e → e ∉ M → e ∉ B → e ∈ F)
    (free : ∀ e ∈ F, e ∉ M ∧ e ∉ B) : Safe star w S (M : Set E) (B : Set E) := by
  have same (X : Finset E) (v : V) : (cnt star (X : Set E) v : ℝ) = Half.taken H X v := by
    unfold cnt Half.taken Half.degree
    congr 2; ext e
    simp only [mem_filter, mem_coe, mem]
    tauto
  induction h with
  | @intro F M B now R legal _ ih =>
    have pick (e : E) : ∃ o : Option E, e ∈ F → R e = o.toFinset ∧ ∀ f, o = some f → f ∈ F.erase e := by
      by_cases he : e ∈ F
      · rcases legal e he with ⟨_, k⟩ | ⟨f, hf, k⟩
        · exact ⟨none, fun _ => ⟨by simp [k], by simp⟩⟩
        · exact ⟨some f, fun _ => ⟨by simp [k], by rintro _ ⟨⟩; exact hf⟩⟩
      · exact ⟨none, fun h => absurd h he⟩
    choose r hr using pick
    refine .intro (fun v hv => ?_) r ?_ ?_
    · rw [same, same]; exact now v hv
    · intro e t m b f hf
      have k := mem_erase.mp ((hr e (cover e t m b)).2 f hf)
      exact ⟨k.1, (free f k.2).1, (free f k.2).2⟩
    · intro e t m b
      have he := cover e t m b
      have s := ih e he (fun f tf mf bf => ?_) (fun f hf => ?_)
      · have a : ((insert e M : Finset E) : Set E) = insert e (M : Set E) := by simp
        have b : ((B ∪ R e : Finset E) : Set E) = add (B : Set E) (r e) := by
          ext f
          rw [(hr e he).1]
          simp [add, Option.mem_toFinset]
        rwa [a, b] at s
      · simp only [mem_insert, mem_union, not_or] at mf bf
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨mf.1, cover f tf mf.2 bf.1⟩, bf.2⟩
      · obtain ⟨x, y⟩ := mem_sdiff.mp hf
        obtain ⟨x, z⟩ := mem_erase.mp x
        simp only [mem_insert, mem_union, not_or]
        exact ⟨⟨x, (free f z).1⟩, (free f z).2, y⟩

/-- Every finite set of vertices of an infinite simple graph is safe at the start. -/
theorem start {H : E → Finset V} (mem : ∀ e v, e ∈ star v ↔ v ∈ H e)
    (pair : ∀ e, ∃ i j, i ≠ j ∧ H e = {i, j}) (inj : Function.Injective H) {d : ℕ} (hd : 2 ≤ d)
    (deg : ∀ v, (star v).card ≤ d) (S : Finset V) :
    Safe star (Half.Root.graphWidth d) S ∅ ∅ := by
  let Y := S.biUnion star
  let T := S ∪ Y.biUnion H
  let H' : E → Finset {v // v ∈ T} := fun e => (H e).subtype (· ∈ T)
  have mem' (e : E) (v : {v // v ∈ T}) : v ∈ H' e ↔ v.1 ∈ H e := mem_subtype
  have inT {e} (he : e ∈ Y) {v} (hv : v ∈ H e) : v ∈ T :=
    mem_union_right _ (mem_biUnion.mpr ⟨e, he, hv⟩)
  have simple : Half.Root.Scale.Simple H' Y := by
    constructor
    · intro e he
      obtain ⟨i, j, ne, k⟩ := pair e
      refine ⟨⟨i, inT he (by simp [k])⟩, ⟨j, inT he (by simp [k])⟩, by simpa using ne, ?_⟩
      ext v
      have q : v.1 ∈ H e ↔ v.1 = i ∨ v.1 = j := by rw [k]; simp
      rw [mem', q]
      simp [Subtype.ext_iff]
    · intro e he f hf eq
      apply inj
      ext v
      constructor <;> intro hv
      · exact (mem' f ⟨v, inT he hv⟩).1 (eq ▸ (mem' e ⟨v, inT he hv⟩).2 hv)
      · exact (mem' e ⟨v, inT hf hv⟩).1 (eq ▸ (mem' f ⟨v, inT hf hv⟩).2 hv)
  have small (v) : Half.degree H' Y v ≤ d := by
    refine le_trans (card_le_card fun e he => ?_) (deg v.1)
    exact (mem e v.1).2 ((mem' e v).1 (mem_filter.mp he).2)
  have k := Half.Root.simple_lead hd simple small
  have k' : Half.Keeps (fun _ M B => ∀ v ∈ S, Half.taken H M v - Half.taken H B v ≤
      Half.Root.graphWidth d) Y ∅ ∅ := by
    refine k.weaken fun _ M B h v hv => ?_
    have := h ⟨v, mem_union_left _ hv⟩
    simpa [Half.taken, Half.degree, mem'] using this
  simpa using of_finite mem k' (fun e t _ _ => mem_biUnion.mpr t) (by simp)

end
end Infinite
