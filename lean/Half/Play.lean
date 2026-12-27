import Half.Respond

/-! Induction over the game and the bound for the lead, end of Section 7 of the paper. -/

namespace Half
open Finset
variable {V E : Type} [DecidableEq E] {F M B X : Finset E}

/-- The three sets of labels always partition the board. -/
structure Position (X F M B : Finset E) : Prop where
  all : F ∪ M ∪ B = X
  fm : Disjoint F M
  fb : Disjoint F B
  mb : Disjoint M B
  count : B.card ≤ M.card

lemma begin_play (X : Finset E) : Position X X ∅ ∅ := by constructor <;> simp

lemma Position.next (h : Position X F M B) {e : E} {R : Finset E}
    (he : e ∈ F) (hr : Reply (F.erase e) R) :
    Position X ((F.erase e) \ R) (insert e M) (B ∪ R) := by
  have r : R ⊆ F.erase e ∧ R.card ≤ 1 := by
    rcases hr with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · simp
    exact ⟨singleton_subset_iff.mpr hf, by simp⟩
  have sub : ∀ f ∈ R, f ≠ e ∧ f ∈ F := fun f hf => mem_erase.mp (r.1 hf)
  have fm := disjoint_left.mp h.fm
  have fb := disjoint_left.mp h.fb
  have mb := disjoint_left.mp h.mb
  constructor
  · rw [← h.all]
    ext
    simp only [mem_union,mem_insert,mem_sdiff,mem_erase]
    grind
  · rw [disjoint_left]; simp only [mem_sdiff,mem_erase,mem_insert]; grind
  · rw [disjoint_left]; simp only [mem_sdiff,mem_erase,mem_union]; grind
  · rw [disjoint_left]; simp only [mem_union,mem_insert]; grind
  rw [card_insert_of_notMem (fm he)]
  exact (card_union_le _ _).trans (Nat.add_le_add h.count r.2)

lemma Position.exhausted (h : Position X ∅ M B) : M ∪ B = X := by simpa using h.all

variable [DecidableEq V] [Fintype V]
omit [Fintype V] in
lemma Position.sum (H : E → Finset V) (h : Position X ∅ M B) (v : V) : taken H M v + taken H B v = taken H X v := by
  rw [← h.exhausted]
  unfold taken degree
  rw [filter_union,card_union_of_disjoint (h.mb.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]

/-- A single extra weight t at i suffices to separate any violating vertex. -/
lemma separate {x : V → ℝ} (h : ∀ p, Pos p → ∑ i, p i * x i ≤ 0) (i : V) : x i ≤ 0 := by
  by_contra! hi
  let t := (1 + |∑ j, x j|) / x i
  have ht : 0 < t := by unfold t; positivity
  have k := h (fun j => 1 + if j = i then t else 0) (by
    intro j; dsimp only; split <;> positivity)
  simp only [add_mul, one_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true, t, div_mul_cancel₀ _ hi.ne'] at k
  linarith [neg_le_abs (∑ j, x j)]

/-- Induction over the free labels, including labels with no vertex. -/
lemma tree {C : Finset E → Finset E → Finset E → Prop}
    (I : Finset E → Finset E → Finset E → Prop)
    (initial : I X ∅ ∅)
    (safe : ∀ {F M B}, Position X F M B → I F M B → C F M B)
    (step : ∀ {F M B}, Position X F M B → I F M B →
      ∀ e ∈ F, ∃ D, Reply (F.erase e) D ∧ I ((F.erase e) \ D) (insert e M) (B ∪ D)) :
    Keeps C X ∅ ∅ := by
  suffices ∀ F M B, Position X F M B → I F M B → Keeps C F M B from
    this X ∅ ∅ (begin_play X) initial
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro M B pos inv
    choose! R leg ok using step pos inv
    exact .intro (safe pos inv) R leg fun e he => ih _
      ⟨sdiff_subset.trans (erase_subset e F),fun h => notMem_erase e F (mem_sdiff.mp (h he)).1⟩
      _ _ (pos.next he (leg e he)) (ok e he)

omit [DecidableEq E] in
lemma some_reply (F : Finset E) : ∃ D, Reply F D := by
  rcases F.eq_empty_or_nonempty with h|⟨f,hf⟩
  · exact ⟨∅,.inl ⟨h,rfl⟩⟩
  exact ⟨{f},.inr ⟨f,hf,rfl⟩⟩

/-- Every condition that holds in all positions is kept by any play. -/
lemma any_play {C : Finset E → Finset E → Finset E → Prop}
    (safe : ∀ {F M B}, Position X F M B → C F M B) : Keeps C X ∅ ∅ :=
  tree (fun _ _ _ => True) trivial (fun pos _ => safe pos)
    fun {F _ _} _ _ e _ => (some_reply (F.erase e)).imp fun _ h => ⟨h,trivial⟩

end Half

namespace Half.Root
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype V] {F M B Y : Finset E} {H : E → Finset V}

lemma incidence (H : E → Finset V) (F : Finset E) (p : V → ℝ) :
    ∑ e ∈ F, price H p e = ∑ i, p i * taken H F i := by
  calc
    _ = ∑ e ∈ F, ∑ i : V, if i ∈ H e then p i else 0 := by simp [price]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

omit [Fintype V] in
lemma count [DecidableEq E] (pos : Position Y F M B) (v : V) :
    taken H M v + taken H B v ≤ taken H Y v := by
  have s : M ∪ B ⊆ Y := by rw [← pos.all,union_assoc]; exact subset_union_right
  unfold taken degree
  rw [← Nat.cast_add,← card_union_of_disjoint (pos.mb.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s))

def Lead [DecidableEq E] (H : E → Finset V) (Y : Finset E) (w : ℝ) :=
  Keeps (fun _ M B => ∀ v, taken H M v - taken H B v ≤ w) Y ∅ ∅

omit [Fintype V] in
lemma easy [DecidableEq E] {d : ℕ} (deg : ∀ v, degree H Y v ≤ d) : Lead H Y d := by
  apply any_play
  intro F M B pos v
  have k : taken H Y v ≤ d := Nat.cast_le.mpr (deg v)
  have nn : 0 ≤ taken H B v := Nat.cast_nonneg _
  linarith [count (H:=H) pos v]

namespace Scale
variable (u : Scale) (H : E → Finset V) (X : Dep V) {p q : V → ℝ}

def bill (F M B : Finset E) (p : V → ℝ) :=
  (1-27/20*u.η)*(∑ e ∈ M, price H p e) - (∑ e ∈ B, price H p e)
    - ((6+u.limit)*u.K+2)*(∑ v, p v) + 5*u.Pool X univ p + u.J H X F p

lemma bill_scale (F M B : Finset E) (hp : Pos p) {c : ℝ} (hc : 0 < c) :
    u.bill H X F M B (c • p) = c*u.bill H X F M B p := by
  simp only [bill,price_scale,u.Pool_scale X _ hp hc,u.J_scale H X hp hc,
    Pi.smul_apply,smul_eq_mul,← mul_sum]
  ring

lemma bill_gain (F M B : Finset E) (hp : Pos p) (hq : Pos q) :
    100*u.bill H X F M B p + u.bill H X F M B q + 5*u.gap X p q ≤
      100*u.bill H X F M B (mix p q) := by
  have j := u.J_plus H X hp (hq.scale (by norm_num : (0:ℝ)<1/100)) F
  rw [u.J_scale H X hq (by norm_num : (0:ℝ)<1/100)] at j
  simp only [bill,gap,mix,price_plus,price_scale,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,sum_add_distrib,← mul_sum]
  linarith only [j]

variable [DecidableEq E]

lemma run (b : Bounded u X) (edges : Local X H Y) (simple : u.simple → Simple H Y) :
    Keeps (fun F M B => Position Y F M B ∧ ∀ v, (1-27/20*u.η)*taken H M v - taken H B v ≤ (6+u.limit)*u.K+2)
      Y ∅ ∅ := by
  apply tree (fun F M B => ∀ p, Pos p → u.bill H X F M B p ≤ 0)
  · intro p hp
    simp only [bill,sum_empty]
    linarith only [u.Pool_upper b univ hp,u.J_bound H X b hp Y]
  · intro F M B pos inv
    refine ⟨pos,fun v => ?_⟩
    apply sub_nonpos.mp
    apply separate (x:=fun j => (1-27/20*u.η)*taken H M j - taken H B j - ((6+u.limit)*u.K+2)) _ v
    intro p hp
    have k := inv p hp
    rw [bill,incidence,incidence] at k
    simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_left_comm (p _) (1-27/20*u.η),← mul_sum]
    linarith only [k,u.Pool_nn X univ hp,u.J_nn H X hp F]
  intro F M B pos inv e he
  have sub : F ⊆ Y := by rw [← pos.all]; exact subset_union_left.trans subset_union_left
  have loc : Local X H F := fun f hf => edges _ (sub hf)
  let N := u.bill H X (F.erase e) (insert e M) B
  have cap (p) (hp : Pos p) : N p + (u.J H X F p - u.J H X (F.erase e) p) ≤
      (1-27/20*u.η)*price H p e := by
    have k := inv p hp
    unfold N bill
    rw [sum_insert (disjoint_left.mp pos.fm he)]
    unfold bill at k
    linarith only [k]
  obtain ⟨D,hd,ok⟩ := respond b loc (fun k => (simple k).sub sub) he N (fun _ hp _ hc => u.bill_scale H X _ _ _ hp hc)
    cap (fun _ _ hp hq => u.bill_gain H X _ _ _ hp hq)
  have sd : D ⊆ F.erase e := by
    rcases hd with ⟨_,rfl⟩|⟨f,hf,rfl⟩
    · exact empty_subset _
    exact singleton_subset_iff.mpr hf
  refine ⟨D,hd,fun p hp => ?_⟩
  have k := ok p hp
  unfold N bill at k
  rw [bill,sum_union (pos.fb.symm.mono_right (sd.trans (erase_subset _ _)))]
  linarith only [k,u.J_sub H X hp (show F.erase e \ D ⊆ F.erase e from sdiff_subset)]

theorem win {d : ℕ} {w : ℝ} (b : Bounded u X) (edges : Local X H Y) (simple : u.simple → Simple H Y)
    (deg : ∀ v, degree H Y v ≤ d)
    (budget : (6+u.limit)*u.K + 2 + 27/40*u.η*d ≤ (1-27/40*u.η)*w) : Lead H Y w := by
  apply (u.run H X b edges simple).weaken
  intro F M B k v
  have cap : taken H M v + taken H B v ≤ d :=
    (count k.1 v).trans (Nat.cast_le.mpr (deg v))
  apply le_of_mul_le_mul_left _ (by linarith [u.small] : 0 < 1-27/40*u.η)
  linarith only [k.2 v,mul_le_mul_of_nonneg_left cap u.pos.le,budget]

end Scale
end
end Half.Root
