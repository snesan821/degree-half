import Half.Maker

/-! The potential from a random walk, Lemma 14 of the paper. -/

namespace Half.Root.Walk
open Finset
noncomputable section

/-- Expected squared excess over y after n fair unit steps. -/
def U : ℕ → ℝ → ℝ
  | 0, y => (max (-y) 0)^2
  | n+1, y => (U n (y-1) + U n (y+1))/2

lemma symm (n : ℕ) (y : ℝ) : U n y + U n (-y) = n+y^2 := by
  induction n generalizing y with
  | zero =>
    simp only [U,neg_neg,Nat.cast_zero]
    rcases le_total 0 y with h|h <;>
      simp [h,neg_nonpos.mpr,neg_nonneg.mpr]
  | succ n ih =>
    rw [U,U,show -y-1 = -(y+1) by ring,show -y+1 = -(y-1) by ring]
    push_cast
    linarith only [ih (y-1),ih (y+1)]

lemma center (n : ℕ) : U n 0 = n/2 := by
  have a := symm n 0
  rw [neg_zero] at a
  linarith

def delta (n : ℕ) (y : ℝ) := U (n+2) y - U n y

lemma opposite (n : ℕ) (y : ℝ) : delta n y + delta n (-y) = 2 := by
  have a := symm (n+2) y
  push_cast at a
  unfold delta
  linarith only [a,symm n y]

lemma positive_side {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) : delta 0 y ≤ delta 0 x := by
  have f (t : ℝ) (h : 0 ≤ t) : delta 0 t = (max (2-t) 0)^2/4 := by
    unfold delta
    simp only [U,show -(t-1-1) = 2-t by ring, show -(t-1+1) = -t by ring,
      show -(t+1-1) = -t by ring,max_eq_right (neg_nonpos.mpr h),
      max_eq_right (show -(t+1+1) ≤ 0 by linarith)]
    ring
  rw [f x a,f y (a.trans b)]
  gcongr

lemma decreasing (n : ℕ) : Antitone (delta n) := by
  induction n with
  | zero =>
    intro x y h
    rcases le_total 0 x with a|a
    · exact positive_side a h
    rcases le_total y 0 with b|b
    · linarith [positive_side (neg_nonneg.mpr b) (neg_le_neg h),opposite 0 x,opposite 0 y]
    have r := opposite 0 0
    rw [neg_zero] at r
    linarith [positive_side le_rfl b,positive_side le_rfl (neg_nonneg.mpr a),opposite 0 x]
  | succ n ih =>
    intro x y h
    have step (t : ℝ) : delta (n+1) t = (delta n (t-1) + delta n (t+1))/2 := by
      unfold delta
      rw [show n+1+2 = n+2+1 by omega,U,U.eq_2 t n]
      ring
    rw [step,step]
    exact div_le_div_of_nonneg_right (add_le_add (ih (by linarith)) (ih (by linarith))) (by norm_num)

lemma shared (n : ℕ) {y : ℝ} (h : 0 ≤ y) : delta n y ≤ 1 := by
  have a := opposite n 0
  rw [neg_zero] at a
  linarith [decreasing n h]

lemma below {w x : ℝ} {b : ℕ} (wb : w ≤ (b:ℝ)+1) (h : x < w) : (⌊x⌋:ℝ) ≤ b := by
  have a : (⌊x⌋:ℝ) < (b:ℝ)+1 := (Int.floor_le x).trans_lt (h.trans_le wb)
  have k : ⌊x⌋ < (b:ℤ)+1 := by exact_mod_cast a
  exact_mod_cast (show ⌊x⌋ ≤ (b:ℤ) by omega)

def test {b : ℕ} {w : ℝ} (wb : w ≤ (b:ℝ)+1) {c : ℝ} (cp : 0 < c) (lt : c < 4) : Test w where
  p x t := c*U ⌊t⌋₊ ((b:ℝ)-⌊x⌋)-t
  k := 1
  pos := by norm_num
  finish x h := by simp [U,max_eq_right (sub_nonpos.mpr (below wb h))]
  gain x t := by
    rw [show ⌊(t:ℝ)+1⌋₊ = t+1 by rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.floor_natCast]]
    simp only [Nat.floor_natCast,U.eq_2 ((b:ℝ)-⌊x⌋) t,Int.floor_add_one,Int.floor_sub_one,
      Int.cast_add,Int.cast_sub,Int.cast_one]
    ring_nf
  shared x h t := by
    have j : ⌊(t:ℝ)+2⌋₊ = t+2 := by
      rw [show (t:ℝ)+2 = ((t+2:ℕ):ℝ) by norm_num,Nat.floor_natCast]
    rw [j,Nat.floor_natCast]
    have hi := mul_le_mul_of_nonneg_left (shared t (sub_nonneg.mpr (below wb h))) cp.le
    unfold delta at hi
    linarith

open Test
theorem criterion {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {b : ℕ} {w : ℝ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (dp : 0 < ∑ v, (G.degree v:ℝ)) (wb : w ≤ (b:ℝ)+1)
    (large : (∑ v, (G.degree v:ℝ)) < 4*∑ v, U (G.degree v) b) :
    Forces (fun M B => ∃ v, w ≤ taken ends M v - taken ends B v) G.edgeFinset ∅ ∅ := by
  have up : 0 < ∑ v, U (G.degree v) b := by linarith
  let u := test wb (div_pos dp up) ((div_lt_iff₀ up).mpr large)
  have deg (i : V) : taken ends G.edgeFinset i = G.degree i := by
    simp [taken,degree,ends,← G.incidenceFinset_eq_filter]
  apply force (graph_simple G) u (begin_play _)
  rw [sub_self]
  right
  constructor
  · simp only [total,u,test,deg,Nat.floor_natCast,Pi.zero_apply,Int.floor_zero,Int.cast_zero,
      sub_zero,sum_sub_distrib,← mul_sum,div_mul_cancel₀ _ up.ne',sub_self,le_refl]
  intro empty
  simp_rw [← deg,empty,show taken (ends (V:=V)) ∅ = 0 by funext i; simp [taken,degree],
    Pi.zero_apply,sum_const_zero] at dp
  exact (lt_irrefl _ dp).elim

end
end Half.Root.Walk
