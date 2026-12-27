import Half.Graph

/-! Potentials for Maker and the change of their sum in one round. Lemma 13 of the paper. -/

namespace Half.Root
open Finset
noncomputable section

/-- The three conditions (23), (24) and (25) of the paper. Here `x` is the lead and `t` the number of free edges. -/
structure Test (w : ℝ) where
  p : ℝ → ℝ → ℝ
  k : ℝ
  pos : 0 < k
  finish : ∀ x < w, p x 0 ≤ 0
  gain : ∀ (x : ℝ) (t : ℕ), p (x+1) t + p (x-1) t = 2*(p x (t+1) + k)
  shared : ∀ x < w, ∀ t : ℕ, p x (t+2) - p x t < 2*k

namespace Test
variable {V : Type} [DecidableEq V] [Fintype V] {w : ℝ} {x t : V → ℝ}
  {A B : Finset V} (u : Test w)

def slope (x t : ℝ) := u.p (x+1) (t-1) - u.p x t - u.k
def total (x t : V → ℝ) := ∑ i, u.p (x i) (t i)
def hit (A : Finset V) (i : V) : ℝ := if i ∈ A then 1 else 0
def bid (x t : V → ℝ) (A : Finset V) := ∑ i ∈ A, u.slope (x i) (t i)

omit [DecidableEq V] in
lemma last (below : ∀ i, x i < w) : u.total x 0 ≤ 0 :=
  sum_nonpos fun i _ => u.finish _ (below i)

lemma lone (ne : A.Nonempty) (below : ∀ i, (x+hit A) i < w) : u.total x (hit A) < 0 := by
  have test (i : V) (hi : i ∈ A) : u.p (x i) (hit A i) < 0 := by
    have h := below i
    have a := u.gain (x i) 0
    simp [hit,hi] at h a ⊢
    linarith [u.finish _ h,u.finish (x i-1) (by linarith),u.pos]
  obtain ⟨j,hj⟩ := ne
  apply lt_of_lt_of_eq (b:=∑ _i : V, (0:ℝ)) _ (by simp)
  refine sum_lt_sum (fun i _ => ?_) ⟨j,mem_univ j,test j hj⟩
  by_cases hi : i ∈ A
  · exact (test i hi).le
  have h := below i
  simp [hit,hi] at h ⊢
  exact u.finish _ h

def loss (x t : ℝ) := 2*u.k + u.p x t - u.p x (t-2)

lemma change (x t : V → ℝ) (A B : Finset V)
    (rem : ∀ i, ∃ n : ℕ, t i - hit A i - hit B i = n) :
    u.total (x+hit A-hit B) (t-hit A-hit B) =
      u.total x t + u.bid x t A - u.bid x t B + u.k*((A.card:ℝ)+B.card)
      - ∑ i ∈ A ∩ B, u.loss (x i) (t i) := by
  have c (S : Finset V) : u.k*(S.card:ℝ) = ∑ _i ∈ S, u.k := by simp [mul_comm]
  rw [mul_add,c,c]
  unfold total bid
  have extend (S : Finset V) (f : V → ℝ) :
      (∑ i ∈ S, f i) = ∑ i, if i ∈ S then f i else 0 := by rw [← sum_filter]; simp
  rw [extend A,extend B,extend A,extend B,extend (A ∩ B)]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨n,hn⟩ := rem i
  simp only [Pi.add_apply, Pi.sub_apply, hit,mem_inter]
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b,hit,slope,loss] at hn ⊢
  · rw [show t i-1-1 = t i-2 by ring]; ring
  · ring
  · have k := u.gain (x i) n
    rw [hn,show t i = (n:ℝ)+1 by linarith]
    linarith

lemma rise (below : ∀ i, x i < w) (a : A.card = 2) (b : B.card = 2) (ne : A ≠ B)
    (best : u.bid x t B ≤ u.bid x t A)
    (rem : ∀ i, ∃ n : ℕ, t i - hit A i - hit B i = n) :
    u.total x t < u.total (x+hit A-hit B) (t-hit A-hit B) := by
  have small : (A ∩ B).card ≤ 1 := by
    have strict : A ∩ B ⊂ A := by
      refine ⟨inter_subset_left,fun h => ne (eq_of_subset_of_card_le
        (h.trans inter_subset_right) (by omega))⟩
    have := card_lt_card strict
    omega
  have l : (∑ i ∈ A ∩ B, u.loss (x i) (t i)) < 4*u.k := by
    rcases (A ∩ B).eq_empty_or_nonempty with h|⟨v,hv⟩
    · rw [h,sum_empty]; linarith [u.pos]
    have eq : A ∩ B = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by simpa using small)).symm
    obtain ⟨n,hn⟩ := rem v
    simp [hit,(mem_inter.mp hv).1,(mem_inter.mp hv).2] at hn
    rw [eq,sum_singleton,loss,show t v-2 = n by linarith,show t v = (n:ℝ)+2 by linarith]
    linarith [u.shared _ (below v) n]
  rw [u.change x t A B rem,a,b]
  push_cast
  linarith

end Test
end
end Half.Root
