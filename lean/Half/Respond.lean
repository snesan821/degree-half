import Half.Choice

/-! One legal reply for all tests, Section 7 of the paper. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {u : Scale} {H : E → Finset V} {X : Dep V} {F : Finset E} {e : E}

lemma respond (b : Bounded u X) (edges : Local X H F) (simple : u.simple → Simple H F) (he : e ∈ F)
    (N : (V → ℝ) → ℝ)
    (scale : ∀ p, Pos p → ∀ c : ℝ, 0 < c → N (c • p) = c*N p)
    (cap : ∀ p, Pos p → N p + (u.J H X F p - u.J H X (F.erase e) p) ≤
      (1-27/20*u.η)*price H p e)
    (gain : ∀ p q, Pos p → Pos q → 100*N p + N q + 5*u.gap X p q ≤ 100*N (mix p q)) :
    ∃ D, Reply (F.erase e) D ∧ ∀ p, Pos p → N p ≤ ∑ f ∈ D, price H p f := by
  let T := fun p => Pos p ∧ price H p e = 1 ∧ 0 < N p
  have norm (p) (hp : Pos p) (hn : 0 < N p) : ∃ c : ℝ, 0 < c ∧ T (c • p) := by
    have h : 0 < price H p e := by
      by_contra! l
      linarith only [hn,cap p hp,u.J_sub H X hp (erase_subset e F),
        mul_nonpos_of_nonneg_of_nonpos (by linarith [u.small] : 0 ≤ 1-27/20*u.η) l]
    have hc := inv_pos.mpr h
    exact ⟨_,hc,hp.scale hc,by rw [price_scale,inv_mul_cancel₀ h.ne'],
      by rw [scale _ hp _ hc]; exact mul_pos hc hn⟩
  by_cases ex : ∃ p, T p
  · let S := N '' {p | T p}
    have ne : S.Nonempty := Set.Nonempty.image _ ex
    have bd (p) (hp : T p) : N p ≤ 1-27/20*u.η := by
      have k := cap p hp.1
      rw [hp.2.1,mul_one] at k
      linarith only [k,u.J_sub H X hp.1 (erase_subset e F)]
    have bounded : BddAbove S := by
      refine ⟨1-27/20*u.η,?_⟩
      rintro _ ⟨p,hp,rfl⟩
      exact bd p hp
    obtain ⟨_,⟨p,hp,rfl⟩,high⟩ := exists_lt_of_lt_csSup ne
      (sub_lt_self (sSup S) (by have := u.pos; positivity : 0 < u.η/10100))
    change T p at hp
    have top (q) (hq : T q) : N q + 5*u.gap X p q ≤ N p + u.η/100 := by
      have k := gain p q hp.1 hq.1
      have pos : 0 < N (mix p q) := by
        linarith only [hp.2.2,hq.2.2,k,u.gap_nn X hp.1 hq.1]
      have eq := scale _ (mixing hp.1 hq.1) _ (by norm_num : (0:ℝ)<100/101)
      have ok : T ((100/101:ℝ) • mix p q) := by
        refine ⟨(mixing hp.1 hq.1).scale (by norm_num),?_,by rw [eq]; positivity⟩
        rw [price_scale,mix,price_plus,price_scale,hp.2.1,hq.2.1]
        norm_num
      have low := le_csSup bounded (show N _ ∈ S from ⟨_,ok,rfl⟩)
      linarith only [high,low,eq,k]
    let a := N p + 68/100*u.η
    have ap : 0 < a := by unfold a; have := hp.2.2; have := u.pos; positivity
    have one : a ≤ 1 := by unfold a; linarith [bd p hp,u.pos]
    have bound := cap p hp.1
    rw [hp.2.1] at bound
    obtain ⟨f,hf,ok⟩ := alternative b edges simple he hp.1 hp.2.1 ap one
      (by unfold a; linarith only [bound])
    refine ⟨{f},.inr ⟨f,hf,rfl⟩,fun q hq => ?_⟩
    rw [sum_singleton]
    rcases le_or_gt (N q) 0 with l|l
    · exact l.trans (price_nn hq _ _)
    obtain ⟨c,hc,t⟩ := norm _ hq l
    have k := ok _ t.1 t.2.1
    have en := top _ t
    unfold a at k
    rw [price_scale] at k
    rw [scale _ hq _ hc] at en
    apply le_of_mul_le_mul_left _ hc
    linarith only [k,en]
  have legal : ∃ D, Reply (F.erase e) D := by
    rcases (F.erase e).eq_empty_or_nonempty with h|⟨f,hf⟩
    · exact ⟨∅,.inl ⟨h,rfl⟩⟩
    exact ⟨{f},.inr ⟨f,hf,rfl⟩⟩
  obtain ⟨D,hd⟩ := legal
  refine ⟨D,hd,fun p hp => le_trans ?_ (sum_nonneg fun _ _ => price_nn hp _ _)⟩
  by_contra! l
  obtain ⟨_,_,k⟩ := norm p hp l
  exact ex ⟨_,k⟩

end
end Half.Root.Scale
