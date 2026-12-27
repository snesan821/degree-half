import Half.Cover

/-! The choice of the reply, and Lemma 12 (b) of the paper. -/

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] {F Y : Finset E} {p : V → ℝ} {e : E}
  {C : Finset V} (U : Scale) (H : E → Finset V) (X : Dep V)

lemma stable (hp : Pos p) (hc : C ∈ U.best H X F p) (edges : Local X H F)
    (simple : U.simple → Simple H F) :
    U.Stable H X F C (U.depth H X F p C) p := by
  constructor
  · intro mode deep e he
    obtain ⟨f,s⟩ := mem_internal.mp he
    obtain ⟨v,hv,w,ne,eq,le⟩ := endpoints ((simple mode).1 _ f) p
    refine ⟨v,hv,?_⟩
    have r := U.first_ball H X hp hc edges (simple mode) mode deep v (s hv)
    rw [price,eq,sum_pair ne]
    norm_num [M]
    linarith
  intro S _ B i al cover
  let P := (U.best H X F p).erase C
  let T := insert B (insert (C \ S) P)
  have h (e : E) (he : e ∈ F) : covered (U.best H X F p) (H e) → covered T (H e) := by
    rintro ⟨A,ha,ha'⟩
    by_cases eq : A = C
    · subst A
      rcases cover e (mem_internal.mpr ⟨he,ha'⟩) with l|r
      · exact ⟨B,by simp [T],l⟩
      exact ⟨C \ S,by simp [T],r⟩
    exact ⟨A,by simp [T,P,ha,eq],ha'⟩
  have ok : U.Covers H F T := fun n e he => h e he ((U.optimal H X F p).1 n e he)
  have cost : (∑ e ∈ F, toll T p (H e)) ≤ (∑ e ∈ F, toll (U.best H X F p) p (H e)) + 0 := by
    rw [add_zero]
    exact sum_le_sum fun e he => toll_mono hp (h e he)
  have parts : U.pieces H X F p T ≤
      (U.part H X F p B + U.part H X F p (C \ S)) + U.pieces H X F p P := by
    rw [add_assoc]
    exact (U.insert_part H X hp _ _).trans (add_le_add_right (U.insert_part H X hp _ _) _)
  have k := U.replace H X hc ok cost parts
  rw [zero_add] at k
  exact k.trans (add_le_add ((U.part_min H X F p B).2 _ al)
    ((U.part_min H X F p (C \ S)).2 _ ((U.part_min H X F p C).1.sub sdiff_subset)))

omit [Fintype V] in
lemma live_sub (s : Y ⊆ F) : live H Y ⊆ live H F :=
  biUnion_subset_biUnion_of_subset_left _ s

lemma J_sub (hp : Pos p) (s : Y ⊆ F) : U.J H X Y p ≤ U.J H X F p := by
  apply ((U.optimal H X Y p).2 _ (fun n e he => (U.optimal H X F p).1 n e (s he))).trans
  exact add_le_add (add_le_add (hp.sum_mono (live_sub H s))
    (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => toll_nn hp _ _))
    (sum_le_sum fun _ _ => U.part_sub H X hp s _)

variable [DecidableEq E]

def release (H : E → Finset V) (F : Finset E) (p : V → ℝ) (e : E) :=
  ∑ v ∈ live H F \ live H (F.erase e), p v

lemma deletion (he : e ∈ F) :
    (release H F p e + toll (U.best H X F p) p (H e)) +
    (∑ C ∈ U.best H X F p, (U.part H X F p C - U.part H X (F.erase e) p C)) ≤
    U.J H X F p - U.J H X (F.erase e) p := by
  let P := U.best H X F p
  have ok : U.Covers H (F.erase e) P :=
    fun n f hf => (U.optimal H X F p).1 n f (mem_erase.mp hf).2
  apply le_trans _ (sub_le_sub_left ((U.optimal H X _ p).2 _ ok) (U.J H X F p))
  have a := sum_sdiff (live_sub H (erase_subset e F)) (f:=p)
  have b := sum_erase_add F (fun f => toll P p (H f)) he
  rw [sum_sub_distrib]
  unfold J total pieces release
  unfold P at *
  linarith only [a,b]

lemma accuracy (b : Bounded U X) (edges : Local X H F) (simple : U.simple → Simple H F)
    (hp : Pos p) (he : e ∈ F) (ep : price H p e = 1) :
    ((∃ v w, v ≠ w ∧ H e = {v,w} ∧ p w ≤ p v ∧
      release H F p e + p w ≤ U.J H X F p - U.J H X (F.erase e) p)) ∨
    ∃ C m, e ∈ internal H F C ∧ Allow U X C m ∧ U.Stable H X F C m p ∧
      1-2/3*U.η - peak H (internal H (F.erase e) C) p ≤ U.J H X F p - U.J H X (F.erase e) p := by
  have nn (A : Finset V) (_ : A ∈ U.best H X F p) :
      0 ≤ U.part H X F p A - U.part H X (F.erase e) p A :=
    sub_nonneg.mpr (U.part_sub H X hp (erase_subset e F) _)
  by_cases k : covered (U.best H X F p) (H e)
  · right
    obtain ⟨C,hc,s⟩ := k
    have ne : (H e).Nonempty := by by_contra! r; simp [price,r] at ep
    have st := U.stable H X hp hc edges simple
    have a := (U.part_min H X F p C).1
    have mem := mem_internal.mpr ⟨he,s⟩
    have dr := st.drop a b edges hp mem ne
    rw [ep,mul_one] at dr
    refine ⟨C,_,mem,a,st,?_⟩
    apply le_trans _ (U.deletion H X he)
    apply le_add_of_nonneg_of_le (add_nonneg (sum_nonneg fun j _ => (hp j).le) (toll_nn hp _ _))
    apply le_trans _ (single_le_sum nn hc)
    exact dr.trans (sub_le_sub_left ((U.part_min H X _ p C).2 _ a) _)
  left
  have mode : U.simple := Classical.byContradiction fun n => k ((U.optimal H X F p).1 n e he)
  obtain ⟨v,_,w,ne,eq,le⟩ := endpoints ((simple mode).1 _ he) p
  refine ⟨v,w,ne,eq,le,?_⟩
  apply le_trans _ (U.deletion H X he)
  apply le_add_of_le_of_nonneg _ (sum_nonneg nn)
  rw [eq] at k ⊢
  rw [toll_pair k le]

end
end Half.Root.Scale

namespace Half.Root.Scale
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {H : E → Finset V}
  {F : Finset E} {e : E} {p q : V → ℝ} {u : Scale} {X : Dep V}

omit [DecidableEq E] in
lemma endpoint (b : Bounded u X) (edges : Local X H F) (he : e ∈ F)
    (hp : Pos p) (hq : Pos q) (ep : price H p e = 1) (eq : price H q e = 1)
    {v : V} (hv : v ∈ H e) :
    p v - 67/100*u.η - 5*u.gap X p q ≤ q v := by
  obtain ⟨z,h,l⟩ := u.witness X hp hq
  have sum := single_le_sum (f:=u.regret X univ q z) (fun i _ => h.nn hq i)
    (show 0 ∈ range (Fintype.card V+1) from mem_range.mpr (by omega))
  rw [total_regret] at sum
  have sub : H e ⊆ ball X v (u.rad 0) := by
    have r : 1 ≤ u.rad 0 := by simp [rad]; split <;> decide
    exact fun i hi => ball_mono X v r (next.mpr (edges _ he _ hv hi))
  have k := h.tilt (u:=u) hq (mixing hp hq) (allow_ball b (Nat.zero_le _) sub).2.2
    ⟨v,hv⟩ (singleton_subset_iff.mpr hv) (subset_univ _) (t:=-(3/10*u.η))
    (by norm_num : (0:ℝ) < 3/5) (by linarith [u.small])
    (by rw [min_eq_right (by linarith [u.pos])]; linarith [u.small])
  have mq : (∑ i ∈ H e, mix p q i) = 101/100 := by
    change price H (mix p q) e = _
    rw [mix,price_plus,price_scale,ep,eq]; norm_num
  have v1 : q v ≤ 1 := (hq.le_total hv).trans_eq eq
  have q1 : (∑ i ∈ H e, q i) = 1 := eq
  rw [α,mq,q1,pow_zero,mul_one,sum_singleton,sum_singleton] at k
  simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at k
  have n := u.pos
  rw [one_div,inv_mul_le_iff₀ n] at k
  apply le_of_mul_le_mul_left _ n
  linarith only [k,mul_le_mul_of_nonneg_left (sum.trans l) n.le,
    mul_le_mul_of_nonneg_left v1 (sq_nonneg u.η),sq_nonneg u.η,
    mul_nonneg n.le (u.gap_nn X hp hq)]

lemma alternative (b : Bounded u X) (edges : Local X H F) (simple : u.simple → Simple H F)
    (he : e ∈ F) (hp : Pos p) (ep : price H p e = 1)
    {a : ℝ} (ap : 0 < a) (one : a ≤ 1)
    (cap : a + (u.J H X F p - u.J H X (F.erase e) p) ≤ 1-67/100*u.η) :
    ∃ f ∈ F.erase e, ∀ q, Pos q → price H q e = 1 →
      a - 67/100*u.η - 5*u.gap X p q ≤ price H q f := by
  rcases u.accuracy H X b edges simple hp he ep with ⟨v,w,ne,eq,_,dr⟩|⟨C,m,mem,hh,st,dr⟩
  · have hv : v ∈ H e := by simp [eq]
    have total : p v+p w = 1 := by rwa [price,eq,sum_pair ne] at ep
    have alive : v ∈ live H (F.erase e) := by
      by_contra dead
      have l : p v ≤ release H F p e := hp.le_total
        (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,he,hv⟩,dead⟩)
      linarith [u.pos]
    obtain ⟨f,hf,vf⟩ := mem_biUnion.mp alive
    have nn : 0 ≤ release H F p e := sum_nonneg fun _ _ => (hp _).le
    refine ⟨f,hf,fun q hq q1 => le_trans ?_ (hq.le_total vf)⟩
    linarith only [cap,nn,dr,total,u.pos,endpoint b edges he hp hq ep q1 hv]
  have alt : ∃ f ∈ internal H (F.erase e) C, a ≤ price H p f := by
    by_contra! no
    have l := peak_le ap.le fun f hf => (no f hf).le
    linarith only [cap,l,dr,u.pos]
  obtain ⟨f,hf,af⟩ := alt
  exact ⟨f,(mem_internal.mp hf).1,fun q hq q1 => st.transfer hh b edges hp hq mem
    (inside_mono (erase_subset e F) Subset.rfl hf) ep q1 ap one af⟩

end
end Half.Root.Scale
