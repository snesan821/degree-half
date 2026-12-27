import Half.Grow

/-! Prices of labels, the largest price in a set, balls and the depths allowed for a set. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V E : Type} {p q : V → ℝ} {c : ℝ} {v w : V} {H : E → Finset V}
  {F Y : Finset E} {S C : Finset V} {e : E}

def price (H : E → Finset V) (p : V → ℝ) (e : E) := ∑ i ∈ H e, p i
lemma price_nn (hp : Pos p) (H : E → Finset V) (e : E) : 0 ≤ price H p e :=
  sum_nonneg fun i _ => (hp i).le
lemma price_scale (H : E → Finset V) (c : ℝ) (p : V → ℝ) (e : E) :
    price H (c • p) e = c * price H p e := by simp [price,mul_sum]
lemma price_plus (H : E → Finset V) (p q : V → ℝ) (e : E) :
    price H (p+q) e = price H p e + price H q e := by simp [price,sum_add_distrib]

open Classical in
def internal (H : E → Finset V) (F : Finset E) (C : Finset V) := F.filter fun e => H e ⊆ C
@[simp] lemma mem_internal : e ∈ internal H F C ↔ e ∈ F ∧ H e ⊆ C := by
  classical exact mem_filter
lemma inside_mono (f : Y ⊆ F) (s : S ⊆ C) : internal H Y S ⊆ internal H F C :=
  fun _ he => mem_internal.mpr ⟨f (mem_internal.mp he).1,(mem_internal.mp he).2.trans s⟩

open Classical in
def peak (H : E → Finset V) (F : Finset E) (x : V → ℝ) :=
  (insert (0 : ℝ) (F.image (price H x))).max' (insert_nonempty _ _)

lemma peak_spec (H : E → Finset V) (F : Finset E) (x : V → ℝ) :
    0 ≤ peak H F x ∧ ∀ e ∈ F, price H x e ≤ peak H F x := by
  classical
  exact ⟨le_max' _ _ (mem_insert_self _ _),fun e he =>
    le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (price H x) he))⟩

lemma peak_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ e ∈ F, price H p e ≤ r) : peak H F p ≤ r := by
  classical
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact hr
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact h e he

lemma peak_sub (sub : Y ⊆ F) (x : V → ℝ) : peak H Y x ≤ peak H F x :=
  peak_le (peak_spec _ _ _).1 fun e he => (peak_spec _ _ _).2 e (sub he)

lemma peak_scale (hc : 0 < c) (H : E → Finset V) (F : Finset E) (x : V → ℝ) :
    peak H F (c • x) = c * peak H F x := by
  apply le_antisymm
  · apply peak_le (mul_nonneg hc.le (peak_spec _ _ _).1)
    intro e he
    rw [price_scale]
    exact mul_le_mul_of_nonneg_left ((peak_spec _ _ _).2 e he) hc.le
  rw [mul_comm,← le_div_iff₀ hc]
  apply peak_le (div_nonneg (peak_spec _ _ _).1 hc.le)
  intro e he
  rw [le_div_iff₀ hc,mul_comm,← price_scale]
  exact (peak_spec _ _ _).2 e he

def Local (X : Dep V) (H : E → Finset V) (F : Finset E) := ∀ e ∈ F, X.Clique (H e)
def Bounded (u : Scale) (X : Dep V) := ∀ i, (X.N i).card ≤ u.D
variable [DecidableEq V] {X : Dep V} {u : Scale}

def ball (X : Dep V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | i+1 => (ball X v i).biUnion X.N

lemma next : w ∈ ball X v (Nat.succ 0) ↔ w ∈ X.N v := by simp [ball]
lemma ball_mono (X : Dep V) (v : V) : Monotone (ball X v) :=
  monotone_nat_of_le_succ fun _ w hw => mem_biUnion.mpr ⟨w,hw,X.self w⟩
lemma center (X : Dep V) (v : V) (i : ℕ) : v ∈ ball X v i :=
  ball_mono X v (Nat.zero_le i) (by simp [ball])
lemma ball_trans {a b : ℕ} (h : w ∈ ball X v a) :
    ball X w b ⊆ ball X v (a+b) := by
  induction b with
  | zero => simpa [ball]
  | succ b ih =>
    rw [← Nat.add_assoc,ball,ball]
    exact biUnion_subset_biUnion_of_subset_left _ ih
lemma ball_symm {i : ℕ} (h : w ∈ ball X v i) : v ∈ ball X w i := by
  induction i generalizing w with
  | zero => simpa [ball,eq_comm] using h
  | succ i ih =>
    obtain ⟨j,hj,hw⟩ := mem_biUnion.mp h
    rw [Nat.add_comm]
    exact ball_trans (next.mpr (X.rev _ _ hw)) (ih hj)
lemma ball_card (b : Bounded u X) (v : V) (i : ℕ) : (ball X v i).card ≤ u.D^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    rw [ball,pow_succ]
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=ball X v i) (g:=fun _ => u.D) (fun j _ => b j)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ih

variable [Fintype V]
def graph (u : Scale) (X : Dep V) (i : ℕ) : Dep V where
  N v := if i = Fintype.card V then univ else ball X v (u.rad i + u.rad i)
  self v := by split; exact mem_univ v; exact center X v _
  rev a b h := by
    by_cases e : i = Fintype.card V
    · simp [e]
    simp only [ite_eq_right e] at h ⊢
    exact ball_symm h

lemma D_big (u : Scale) (n : ℕ) : n ≤ u.Dsize n := by
  have h : n ≤ u.rad n := by
    unfold Scale.rad
    split
    · cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
        have k := (show n < 2^n from Nat.lt_two_pow_self).trans_le
          (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
        omega
    have k := (show n < 2^n from Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 9) _)
    omega
  exact (show n < 2^n from Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_left u.two _).trans
    (Nat.pow_le_pow_right (by have := u.two; omega) h))

lemma graph_size (b : Bounded u X) (i : ℕ) (v : V) : ((graph u X i).N v).card ≤ u.Dsize i ^ 2 := by
  simp only [graph]
  split
  · subst i
    rw [card_univ]
    exact (D_big _ _).trans (Nat.le_self_pow (by decide) _)
  rw [Scale.Dsize,pow_two,← pow_add]
  exact ball_card b _ _

def Allow (u : Scale) (X : Dep V) (C : Finset V) (m : ℕ) :=
  m ≤ Fintype.card V ∧ C.card ≤ u.Dsize m ∧ (graph u X m).Clique C

lemma deep (u : Scale) (X : Dep V) (C : Finset V) : Allow u X C (Fintype.card V) :=
  ⟨le_rfl,(card_le_univ _).trans (D_big _ _),fun _ _ => by simp [graph]⟩

lemma Allow.sub {m : ℕ} (h : Allow u X C m) (s : S ⊆ C) : Allow u X S m :=
  ⟨h.1,(card_le_card s).trans h.2.1,fun j hj => s.trans (h.2.2 j (s hj))⟩

lemma allow_ball {i : ℕ} (b : Bounded u X) (hi : i ≤ Fintype.card V) (s : S ⊆ ball X v (u.rad i)) :
    Allow u X S i := by
  refine ⟨hi,(card_le_card s).trans (ball_card b _ _),fun j hj => ?_⟩
  simp only [graph]
  split
  · exact subset_univ _
  exact s.trans (ball_trans (ball_symm (s hj)))

end
end Half.Root
