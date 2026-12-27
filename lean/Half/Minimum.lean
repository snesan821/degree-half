import Half.Constants

/-! Corollary 4 of the paper: only the minimum degree is known. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {d r : ℕ}
  {H : E → Finset V} {Y : Finset E}

def tag (Y : Finset E) (S : V → Finset E) (e : E) (v : V) : V × Option (↥Y) :=
  (v, if e ∈ S v then none else if he : e ∈ Y then some ⟨e,he⟩ else none)

def marked (Y : Finset E) (S : V → Finset E) (H : E → Finset V) (e : E) :=
  (H e).image (tag Y S e)

omit [Fintype V] in
lemma projected (Y : Finset E) (S : V → Finset E) (H : E → Finset V) (e : E) :
    (marked Y S H e).image Prod.fst = H e := by
  rw [marked,image_image]
  exact image_id'

omit [Fintype V] in
lemma marked_simple (S : V → Finset E) (h : Scale.Simple H Y) :
    Scale.Simple (marked Y S H) Y := by
  constructor
  · intro e he
    obtain ⟨a,b,ne,k⟩ := h.1 e he
    exact ⟨tag Y S e a,tag Y S e b,fun eq => ne (congrArg Prod.fst eq),by simp [marked,k]⟩
  intro e he f hf eq
  apply h.2 he hf
  rw [← projected Y S H e,← projected Y S H f,eq]

omit [Fintype V] in
lemma min_transfer {w : ℝ} (hd : 2 ≤ d) (deg : ∀ v, d ≤ degree H Y v)
    (upper : ∀ S : V → Finset E, (∀ v, degree (marked Y S H) Y v ≤ d) →
      Lead (marked Y S H) Y w) :
    Keeps (fun F _ B => F = ∅ → ∀ v, ((d:ℝ)-w)/2 ≤ taken H B v) Y ∅ ∅ := by
  choose S sub count using fun v => exists_subset_card_eq
    (s:=Y.filter fun e => v ∈ H e) (deg v)
  have center (v : V) :
      Y.filter (fun e => (v,none) ∈ marked Y S H e) = S v := by
    ext e
    by_cases k : e ∈ Y
    · have inc : e ∈ S v → v ∈ H e := fun he => (mem_filter.mp (sub v he)).2
      simp [marked,tag,k]
      tauto
    have off : e ∉ S v := fun he => k (mem_filter.mp (sub v he)).1
    simp [k,off]
  have bound : ∀ v, degree (marked Y S H) Y v ≤ d := by
    rintro ⟨v,_|e⟩
    · rw [degree,center,count]
    have s : Y.filter (fun f => (v,some e) ∈ marked Y S H f) ⊆ {e.val} := by
      intro f hf
      obtain ⟨y,h⟩ := mem_filter.mp hf
      obtain ⟨i,_,eq⟩ := mem_image.mp h
      have k := congrArg Prod.snd eq
      simp [tag,y] at k
      grind
    exact (card_le_card s).trans (by rw [card_singleton]; omega)
  have safe := upper S bound
  suffices ∀ F M B, Position Y F M B →
      Keeps (fun _ M B => ∀ v, taken (marked Y S H) M v - taken (marked Y S H) B v ≤ w) F M B →
      Keeps (fun F _ B => F = ∅ → ∀ v, ((d:ℝ)-w)/2 ≤ taken H B v) F M B from
    this _ _ _ (begin_play _) safe
  intro F M B pos play
  induction play with
  | @intro F M B now R legal _ ih =>
    refine .intro ?_ R legal fun e he => ih e he (pos.next he (legal e he))
    rintro rfl v
    have sum := pos.sum (marked Y S H) (v,none)
    have value : taken (marked Y S H) Y (v,none) = d := by rw [taken,degree,center,count]
    have cost : taken (marked Y S H) B (v,none) ≤ taken H B v := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro e he
      obtain ⟨h,k⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h,by rw [← projected Y S H e]; exact mem_image_of_mem Prod.fst k⟩
    linarith only [sum,value,cost,now (v,none)]

theorem minimum_rank (hr : 2 ≤ r) (hd : 2 ≤ d) (rank : ∀ e ∈ Y, (H e).card ≤ r)
    (deg : ∀ v, d ≤ degree H Y v) :
    Keeps (fun F _ B => F = ∅ → ∀ v, ((d:ℝ)-width d ((r-1)*d+1))/2 ≤ taken H B v) Y ∅ ∅ :=
  min_transfer hd deg fun _ b => degree_rank hr hd
    (fun e he => card_image_le.trans (rank e he)) b

theorem minimum_simple (hd : 2 ≤ d) (simple : Scale.Simple H Y)
    (deg : ∀ v, d ≤ degree H Y v) :
    Keeps (fun F _ B => F = ∅ → ∀ v, ((d:ℝ)-graphWidth d)/2 ≤ taken H B v) Y ∅ ∅ :=
  min_transfer hd deg fun S b => simple_lead hd (marked_simple S simple) b

end
end Half.Root
