import Half.Transfer
namespace Half
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {X F M B : Finset (Sym2 V)}
  {u v : V} {p : V → ℝ} {w ε K : ℝ} {A J : Fund V} {R : Region V}

def alive (F : Finset (Sym2 V)) (i : V) := ∃ e ∈ F, i ∈ e
open Classical in
def remain (F : Finset (Sym2 V)) (p : V → ℝ) (i : V) := if alive F i then p i else 0

/-- Contributions of J and the live vertices to a deletion, used separately. -/
structure Payments (X : Finset (Sym2 V)) (ε : ℝ) (A J : Fund V) : Prop where
  part : ∀ F, F ⊆ X → ∀ e ∈ F, ∀ p, Pos p →
    64 * ε * pe p e + (J F p - J (F.erase e) p) ≤ A F p - A (F.erase e) p
  ends : ∀ F, F ⊆ X → ∀ u v, s(u,v) ∈ F → ∀ p, Pos p →
    let L := F.erase s(u,v)
    pe p s(u,v) - (remain L p u + remain L p v) ≤ A F p - A L p

/-- Lemma 7, with a universal upper bound in place of the empty maximum. -/
def Accuracy (X : Finset (Sym2 V)) (ε : ℝ) (J : Fund V) (R : Region V) :=
  ∀ F, F ⊆ X → ∀ u v, s(u,v) ∈ F → ∀ p, Pos p →
    let L := F.erase s(u,v)
    min (p u) (p v) ≤ J F p - J L p ∨
    ∃ C, u ∈ C ∧ v ∈ C ∧ R F p C ∧
      ∀ t : ℝ, 0 ≤ t → (∀ f ∈ L, Inside C f → pe p f ≤ t) →
        (1 - 2*ε) * pe p s(u,v) - t ≤ J F p - J L p

def Voltage (X : Finset (Sym2 V)) (ε : ℝ) (R : Region V) :=
  ∀ F, F ⊆ X → ∀ p, Pos p → ∀ C, R F p C → Flat ε F p C

namespace Budget
variable (a : Budget X w ε K A)
include a

lemma near {e : Sym2 V} (sub : F ⊆ X) (inv : Inv A w F M B) (he : e ∈ F)
    (ex : ∃ p, Threat A w F M B e p) :
    ∃ p, Threat A w F M B e p ∧ ∀ q, Threat A w F M B e q →
      need A w F M B e q ≤ need A w F M B e p + ε := by
  let S := need A w F M B e '' {p | Threat A w F M B e p}
  have ne : S.Nonempty := Set.Nonempty.image _ ex
  have bd : BddAbove S := by
    refine ⟨1 - 64*ε, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    change Threat A w F M B e p at hp
    simpa only [hp.2.1,mul_one] using a.cap sub inv he hp.1
  obtain ⟨_,⟨p,hp,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) a.eps)
  refine ⟨p,hp,fun q hq => ?_⟩
  exact (le_csSup bd (show need A w F M B e q ∈ S from ⟨q,hq,rfl⟩)).trans (by linarith)

lemma both (pay : Payments X ε A J) (acc : Accuracy X ε J R) (volt : Voltage X ε R)
    (sub : F ⊆ X) (inv : Inv A w F M B) (he : s(u,v) ∈ F)
    (hu : alive (F.erase s(u,v)) u) (hv : alive (F.erase s(u,v)) v)
    (ex : ∃ p, Threat A w F M B s(u,v) p) :
    ∃ f ∈ F.erase s(u,v), ∀ q, Threat A w F M B s(u,v) q →
      need A w F M B s(u,v) q ≤ pe q f := by
  obtain ⟨p,hp,top⟩ := a.near sub inv he ex
  have hε := a.eps
  have ep := hp.2.1
  have base : need A w F M B s(u,v) p + 64*ε + (J F p - J (F.erase s(u,v)) p) ≤ 1 := by
    have h := pay.part F sub _ he p hp.1
    have i := inv p hp.1
    rw [ep] at h
    unfold need bill
    unfold bill at i
    linarith
  rcases acc F sub u v he p hp.1 with cross|⟨C,uc,vc,reg,alt⟩
  · rw [pe_mk] at ep
    rcases le_total (p v) (p u) with h|h
    · obtain ⟨f,hf,uf⟩ := hu
      refine ⟨f,hf,fun q hq => ?_⟩
      rw [min_eq_right h] at cross
      apply le_trans _ (hq.1.inc uf)
      linarith [top q hq, (abs_le.mp (a.agree sub inv he hp hq).2.1).2]
    · obtain ⟨f,hf,vf⟩ := hv
      refine ⟨f,hf,fun q hq => ?_⟩
      rw [min_eq_left h] at cross
      apply le_trans _ (hq.1.inc vf)
      linarith [top q hq, (abs_le.mp (a.agree sub inv he hp hq).2.2).2]
  · let t := need A w F M B s(u,v) p + 61*ε
    have ht : 0 ≤ t := by have := hp.2.2; unfold t; positivity
    have exists_alt : ∃ f ∈ F.erase s(u,v), Inside C f ∧ t < pe p f := by
      by_contra! none
      have h := alt t ht none
      rw [ep] at h
      unfold t at h
      linarith
    obtain ⟨f,hf,cf,gt⟩ := exists_alt
    refine ⟨f,hf,fun q hq => ?_⟩
    obtain ⟨en,au,av⟩ := a.agree sub inv he hp hq
    apply le_trans _ (transfer (volt F sub p hp.1 C reg) hε hp.1 hq.1 ep uc vc cf en au av)
    have cap := a.cap sub inv he hp.1
    rw [ep] at cap
    unfold t at gt
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith [top q hq]

lemma normalized {e : Sym2 V} (sub : F ⊆ X) (hp : Pos p) (hn : 0 < need A w F M B e p) :
    ∃ c : ℝ, 0 < c ∧ Threat A w F M B e (c • p) ∧
      need A w F M B e (c • p) = c * need A w F M B e p := by
  let c := (pe p e)⁻¹
  have hc := inv_pos.mpr (hp.edge e)
  have eq : need A w F M B e (c • p) = c * need A w F M B e p := by
    simp only [need, bill, pe_scale, a.scale _ ((erase_subset e F).trans sub) p hp c hc,
      Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring
  exact ⟨c,hc,⟨hp.scale hc, by rw [pe_scale]; exact inv_mul_cancel₀ (hp.edge e).ne',
    eq.symm ▸ mul_pos hc hn⟩,eq⟩

lemma respond (pay : Payments X ε A J) (acc : Accuracy X ε J R) (volt : Voltage X ε R)
    (sub : F ⊆ X) (inv : Inv A w F M B) {e : Sym2 V} (he : e ∈ F) :
    ∃ D, Reply (F.erase e) D ∧ ∀ p, Pos p → need A w F M B e p ≤ ∑ f ∈ D, pe p f := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    let L := F.erase s(u,v)
    have ends : ∀ p, Pos p → need A w F M B s(u,v) p ≤ remain L p u + remain L p v := by
      intro p hp
      have h := pay.ends F sub u v he p hp
      have i := inv p hp
      unfold need bill
      unfold bill at i
      dsimp only [L] at *
      linarith
    by_cases hu : alive L u
    · by_cases hv : alive L v
      · by_cases ex : ∃ p, Threat A w F M B s(u,v) p
        · obtain ⟨f,hf,ok⟩ := a.both pay acc volt sub inv he hu hv ex
          refine ⟨{f},.inr ⟨f,hf,rfl⟩,fun p hp => ?_⟩
          rw [sum_singleton]
          rcases le_or_gt (need A w F M B s(u,v) p) 0 with h|h
          · exact h.trans (hp.edge _).le
          obtain ⟨c,hc,ht,eq⟩ := a.normalized sub hp h
          have k := ok _ ht
          rw [eq,pe_scale] at k
          exact le_of_mul_le_mul_left k hc
        obtain ⟨D,hd⟩ := someReply L
        refine ⟨D,hd,fun p hp => le_trans ?_ (sum_nonneg fun f _ => (hp.edge f).le)⟩
        by_contra! h
        obtain ⟨_,_,ht,_⟩ := a.normalized sub hp h
        exact ex ⟨_,ht⟩
      obtain ⟨f,hf,uf⟩ := id hu
      refine ⟨{f},.inr ⟨f,hf,rfl⟩,fun p hp => (ends p hp).trans ?_⟩
      simpa [remain,hu,hv] using hp.inc uf
    by_cases hv : alive L v
    · obtain ⟨f,hf,vf⟩ := id hv
      refine ⟨{f},.inr ⟨f,hf,rfl⟩,fun p hp => (ends p hp).trans ?_⟩
      simpa [remain,hu,hv] using hp.inc vf
    obtain ⟨D,hd⟩ := someReply L
    refine ⟨D,hd,fun p hp => (ends p hp).trans ?_⟩
    simp only [remain,hu,hv,ite_false,add_zero]
    exact sum_nonneg fun f _ => (hp.edge f).le

end Budget
end
end Half
