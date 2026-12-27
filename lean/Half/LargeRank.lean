import Half.Value

/-! A regular board of large rank on which Maker can take every label at some vertex. -/
namespace Half.Root
open Finset
variable {d : ℕ}

def face (a : Fin d × Bool) : Finset (Fin d → Bool) :=
  univ.filter fun x => x a.1 = a.2

lemma face_degree (x : Fin d → Bool) : degree face univ x = d := by
  have h : univ.filter (fun a => x ∈ face a) = univ.image (fun i => (i,x i)) := by
    ext ⟨i,b⟩
    simp [face]
  rw [degree,h,card_image_of_injective _ (by intro i j e; exact congrArg Prod.fst e)]
  simp

lemma face_rank (a : Fin d × Bool) : (face a).card = 2^(d-1) := by
  let P := fun x : Fin d → Bool => x a.1 = a.2
  have eq : (face a).card = (univ.filter fun x => ¬ P x).card := by
    apply card_bij' (fun x _ i => !(x i)) (fun x _ i => !(x i))
    · intro x hx
      simp [face] at hx
      simp [P,hx]
    · intro x hx
      simp [P] at hx
      simp [face]
      cases h : x a.1 <;> cases k : a.2 <;> simp_all
    · intro x _; funext i; simp
    · intro x _; funext i; simp
  have h := card_filter_add_card_filter_not (s:=univ) P
  change (face a).card + _ = _ at h
  rw [← eq,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  have dp := a.1.isLt
  have e : 2^d = 2^(d-1)*2 := by
    conv => lhs; arg 2; rw [show d = d-1+1 by omega]
    rw [pow_succ]
  omega

/-- Maker answers the most recent threat to take both members of a pair. -/
lemma paired {E : Type} [DecidableEq E] {Y : Finset E}
    {C : Finset E → Finset E → Finset E → Prop} (play : Keeps C Y ∅ ∅)
    (mate : E → E) (inv : Function.Involutive mate) (ne : ∀ a, mate a ≠ a) :
    ∃ M B, Position Y ∅ M B ∧ C ∅ M B ∧ ∀ a ∈ B, mate a ∉ B := by
  suffices ∀ F M B, Keeps C F M B → Position Y F M B →
      (∀ a ∈ B, mate a ∉ B) →
      (∀ a ∈ B, mate a ∈ F → ∀ b ∈ B, mate b ∈ F → a = b) →
      ∃ M' B', Position Y ∅ M' B' ∧ C ∅ M' B' ∧ ∀ a ∈ B', mate a ∉ B' from
    this _ _ _ play (begin_play Y) (by simp) (by simp)
  intro F M B h
  induction h with
  | @intro F M B now R legal _ ih =>
    intro pos safe pending
    rcases F.eq_empty_or_nonempty with rfl|non
    · exact ⟨M,B,pos,now,safe⟩
    have move : ∃ e ∈ F, ∀ a ∈ B, mate a ∉ F.erase e := by
      by_cases k : ∃ a ∈ B, mate a ∈ F
      · obtain ⟨a,ha,live⟩ := k
        refine ⟨mate a,live,fun b hb bad => ?_⟩
        obtain ⟨diff,f⟩ := mem_erase.mp bad
        exact diff (congrArg mate (pending b hb f a ha live))
      obtain ⟨e,he⟩ := non
      exact ⟨e,he,fun a ha bad => k ⟨a,ha,(mem_erase.mp bad).2⟩⟩
    obtain ⟨e,he,done⟩ := move
    apply ih e he (pos.next he (legal e he))
    · rcases legal e he with ⟨_,r⟩|⟨f,hf,r⟩
      · simpa [r] using safe
      rw [r]
      simp only [mem_union,mem_singleton]
      have fixed := inv f
      have diff := ne f
      grind
    intro a ha la b hb lb
    have ra := (mem_union.mp ha).resolve_left fun k => done a k (mem_sdiff.mp la).1
    have rb := (mem_union.mp hb).resolve_left fun k => done b k (mem_sdiff.mp lb).1
    rcases legal e he with ⟨_,r⟩|⟨f,_,r⟩ <;> simp_all

/-- Maker can take every label at some vertex. -/
theorem face_force : Forces (fun M _ => ∃ x, degree (face (d:=d)) M x = d) univ ∅ ∅ := by
  refine (determined _ _ _ _).resolve_right fun h => ?_
  let mate := fun a : Fin d × Bool => (a.1,!a.2)
  obtain ⟨M,B,pos,no,safe⟩ := paired h mate
    (by intro a; simp [mate]) (by rintro ⟨i,b⟩; simp [mate])
  let x : Fin d → Bool := fun i => decide ((i,false) ∈ B)
  have zero : degree face B x = 0 := by
    suffices B.filter (fun e => x ∈ face e) = ∅ by simp [degree,this]
    apply filter_eq_empty_iff.mpr
    rintro ⟨i,_|_⟩ hi
    · simp [face,x,hi]
    have no := safe (i,true) hi
    simp [mate] at no
    simp [face,x,no]
  have sum := pos.split (H:=face) x
  rw [face_degree] at sum
  exact no rfl ⟨x,by omega⟩

end Half.Root
