import Half.Cuts
namespace Half
open Finset Par
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {d i m : ℕ} {F X : Finset (Sym2 V)}
  {v w : V} {C S : Finset V} {p : V → ℝ}

def neighbors (F : Finset (Sym2 V)) (v : V) := univ.filter fun w => s(v,w) ∈ F

def ball (F : Finset (Sym2 V)) (v : V) : ℕ → Finset V
  | 0 => {v}
  | i+1 => (ball F v i).biUnion fun j => insert j (neighbors F j)

@[simp] lemma mem_neighbors : w ∈ neighbors F v ↔ s(v,w) ∈ F := by simp [neighbors]

lemma mem_ball_succ : w ∈ ball F v (i+1) ↔ ∃ j ∈ ball F v i, w = j ∨ s(j,w) ∈ F := by
  simp [ball,mem_biUnion]

lemma ball_mono (F : Finset (Sym2 V)) (v : V) : Monotone (ball F v) :=
  monotone_nat_of_le_succ fun _ w hw => mem_ball_succ.mpr ⟨w,hw,Or.inl rfl⟩

lemma center (F : Finset (Sym2 V)) (v : V) (i : ℕ) : v ∈ ball F v i :=
  ball_mono F v (Nat.zero_le i) (by simp [ball])

lemma ball_graph (h : F ⊆ X) (v : V) (i : ℕ) : ball F v i ⊆ ball X v i := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    intro w hw
    obtain ⟨j,hj,k⟩ := mem_ball_succ.mp hw
    exact mem_ball_succ.mpr ⟨j,ih hj,k.imp_right (fun t => h t)⟩

lemma ball_left (h : s(v,w) ∈ F) (i : ℕ) : ball F w i ⊆ ball F v (i+1) := by
  induction i with
  | zero =>
    rw [ball,singleton_subset_iff]
    exact mem_ball_succ.mpr ⟨v,center _ _ _,Or.inr h⟩
  | succ i ih =>
    intro k hk
    obtain ⟨j,hj,h'⟩ := mem_ball_succ.mp hk
    exact mem_ball_succ.mpr ⟨j,ih hj,h'⟩

lemma ball_symm (h : w ∈ ball F v i) : v ∈ ball F w i := by
  induction i generalizing w with
  | zero => simpa [ball,eq_comm] using h
  | succ i ih =>
    obtain ⟨j,hj,rfl|he⟩ := mem_ball_succ.mp h
    · exact ball_mono _ _ (Nat.le_succ _) (ih hj)
    exact ball_left (Sym2.eq_swap ▸ he : s(w,j) ∈ F) i (ih hj)

lemma neighbors_card (b : Board d F) (v : V) : (neighbors F v).card ≤ d := by
  apply le_trans _ (b.2 v)
  apply card_le_card_of_injOn (fun j => s(v,j))
  · intro j hj
    exact mem_filter.mpr ⟨mem_neighbors.mp hj,by simp⟩
  · intro j _ k _ h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    exact h.2.trans h.1

lemma ball_card (b : Board d F) (v : V) (i : ℕ) : (ball F v i).card ≤ (d+1)^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    rw [ball,pow_succ]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j ∈ ball F v i, (d+1) := sum_le_sum fun j _ =>
        (card_insert_le _ _).trans (Nat.add_le_add_right (neighbors_card b _) _)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ih

omit [Fintype V] [DecidableEq V] in
lemma internal_sub (F : Finset (Sym2 V)) (C : Finset V) : internal F C ⊆ F :=
  fun _ he => (mem_internal.mp he).1

lemma ball_part (hv : v ∈ C) (F : Finset (Sym2 V)) (i : ℕ) : ball (internal F C) v i ⊆ C := by
  induction i with
  | zero => simpa [ball]
  | succ i ih =>
    intro w hw
    obtain ⟨j,hj,rfl|he⟩ := mem_ball_succ.mp hw
    · exact ih hj
    exact (mem_internal.mp he).2 w (by simp)

def mask (S : Finset V) (x : V → ℝ) (j : V) := if j ∈ S then x j else 0

lemma mask_cost (b : Board d F) (S : Finset V) {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ e ∈ F, pe (mask S x) e ≤ d * ∑ j ∈ S, x j := by
  have k := degree_cost b (p:=mask S x) (fun j => by unfold mask; split; exact hx j; exact le_rfl)
  simpa [mask,← sum_filter] using k

lemma cut_shell (b : Board d F) (hp : Pos p) (v : V) (i : ℕ) :
    cut F p (ball F v i) ≤ d * ∑ j ∈ ball F v (i+1) \ ball F v i, p j := by
  classical
  unfold cut
  apply le_trans _ (mask_cost (b.sub (filter_subset (Cross (ball F v i)) F)) _ fun j => (hp j).le)
  refine sum_le_sum fun e => ?_
  induction e using Sym2.inductionOn with
  | _ j k =>
    intro he
    obtain ⟨hf,h⟩ := mem_filter.mp he
    rw [ce_mk,pe_mk]
    rcases cross_mk.mp h with ⟨hj,hk⟩|⟨hk,hj⟩
    · have k' := mem_ball_succ.mpr ⟨j,hj,Or.inr hf⟩
      simp [mask,hj,hk,k']
    have j' := mem_ball_succ.mpr ⟨k,hk,Or.inr (show s(k,j) ∈ F by rwa [Sym2.eq_swap])⟩
    simp [mask,hj,hk,j']

def original (X : Finset (Sym2 V)) (b : Board d X) (hd : 47 ≤ Real.log d) : Rows V d where
  U i v := ball X v (r d i)
  size i _ v := ball_card b v _
  floorG i hi := (one_le_pow₀ (by linarith [r_big hd hi])).trans (growth hd hi).1
  pos := eps_pos hd
  small := by linarith [eps_lt hd]

lemma Expanded.growth (exp : Expanded d F p C m) (hd : 47 ≤ Real.log d) (hp : Pos p)
    (b : Board d X) (sub : F ⊆ X) : (original X b hd).Growth C p m := by
  intro i hi le v hv
  let Y := internal F C
  have sy : Y ⊆ X := (internal_sub F C).trans sub
  have by' := b.sub sy
  have grow (j : ℕ) (hj : j ≤ r d i) :
      (1+h d i)^j * p v ≤ ∑ k ∈ ball Y v j, p k := by
    induction j with
    | zero => simp [ball]
    | succ j ih =>
      have le' := Nat.le_of_succ_le hj
      have sz := (card_le_card (ball_mono Y v le')).trans (ball_card by' v (r d i))
      have step := (exp.small i hi le _ (ball_part hv F j) sz).trans (cut_shell by' hp v j)
      have dpos : 0 < (d:ℝ) := by exact_mod_cast d_pos hd
      have add := sum_sdiff (ball_mono Y v (Nat.le_succ j)) (f:=p)
      have k := mul_le_mul_of_nonneg_left (ih le') (add_pos zero_lt_one (h_pos hd hi)).le
      rw [pow_succ']
      apply le_of_mul_le_mul_left _ dpos
      linarith only [step,congrArg (fun t => (d:ℝ)*t) add,mul_le_mul_of_nonneg_left k dpos.le]
  apply (mul_le_mul_of_nonneg_right (ball_growth hd hi) (hp v).le).trans
  apply (grow _ le_rfl).trans
  exact hp.sum_mono (subset_inter (ball_part hv F _) (ball_graph sy _ _))

end
end Half
