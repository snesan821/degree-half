import Half.Tilt

/-! The numbers of Section 4 of the paper for both cases, and Lemma 7. The flag `simple` marks case G. -/

namespace Half.Root
open Finset Real
noncomputable section

structure Scale where
  D : ℕ
  two : 2 ≤ D
  big : 6 ≤ log D
  η : ℝ
  pos : 0 < η
  small : η ≤ 3/8
  simple : Bool
  extra : simple → 36/5 ≤ log D ∧ η ≤ 3/10

def Scale.rad (u : Scale) (i : ℕ) :=
  if u.simple then (if i = 0 then 1 else 23*6^(i-1)) else 5*9^i
def M (i : ℕ) : ℝ := 128^i
def decay (i : ℕ) : ℝ := (1/3)^i
def Scale.limit (u : Scale) : ℝ := if u.simple then 14/3 else 6
def Scale.h (u : Scale) (i : ℕ) := if i = 0 then 0 else u.limit-6*decay i
def Scale.err (u : Scale) (i : ℕ) := (if u.simple then 3/5 else 2/5) * decay i
def Scale.tax (u : Scale) : ℝ := if u.simple then 11/20 else 3/8
def Scale.spare (u : Scale) : ℝ := if u.simple then 1/20 else 1/40
def weight (i : ℕ) : ℝ := (1/4)^i

lemma decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity
lemma decay_le (i : ℕ) : decay i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma Scale.hgap (u : Scale) {i m : ℕ} (im : i < m) (base : u.simple → i ≠ 0) :
    u.h i + 4*decay i ≤ u.h m := by
  have a : decay m ≤ decay (i+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) im
  unfold decay at a
  rw [pow_succ] at a
  rw [h,h,ite_eq_right (by omega : m ≠ 0)]
  by_cases eq : i = 0
  · subst i
    have n : u.simple = false := Bool.eq_false_iff.mpr (fun h => base h rfl)
    simp [limit,n,decay] at *
    linarith
  rw [ite_eq_right eq]
  unfold decay
  linarith

lemma geom {r : ℝ} (hr : 0 ≤ r) (lt : r < 1) (n : ℕ) :
    (∑ j ∈ range n, r^j) ≤ 1/(1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  linarith [geom_sum_mul r n, pow_nonneg hr n]

namespace Scale
variable (u : Scale)

def K := (if u.simple then 4 else 15) * log u.D / u.η
def Dsize (i : ℕ) := u.D ^ u.rad i
def α (i : ℕ) := 1 / (u.η * 32^i)
def t (i : ℕ) := u.η * weight i
def fee (i : ℕ) := u.h i * u.K

lemma Kbig : 128 ≤ (u.limit-2)*u.K/2 ∧ 3 ≤ u.spare * u.K := by
  by_cases l : u.simple
  · obtain ⟨a,b⟩ := u.extra l
    have k : 96 ≤ u.K := by rw [K,ite_eq_left l,le_div_iff₀ u.pos]; linarith
    simp only [limit,spare,ite_eq_left l]
    constructor <;> linarith
  have k : 120 ≤ u.K := by rw [K,ite_eq_right l,le_div_iff₀ u.pos]; linarith [u.big,u.small]
  simp only [limit,spare,ite_eq_right l]
  constructor <;> linarith
lemma kp : 0 < u.K := by
  have := u.Kbig.2
  unfold spare at this; split at this <;> linarith
lemma ap (i : ℕ) : 0 < u.α i := by unfold α; have := u.pos; positivity
lemma tp (i : ℕ) : 0 < u.t i := by unfold t weight; have := u.pos; positivity
lemma ts (i : ℕ) : u.t i ≤ 3/8 :=
  (mul_le_of_le_one_right u.pos.le (show weight i ≤ 1 from
    pow_le_one₀ (by norm_num) (by norm_num))).trans u.small
lemma pay (i : ℕ) : u.α i * u.t i * M i = 1 := by
  have := u.pos
  rw [α,t,weight,M]
  rw [show (128:ℝ)^i = 32^i*4^i by rw [← mul_pow]; norm_num, div_pow, one_pow]
  field_simp
lemma fee_nn (i : ℕ) : 0 ≤ u.fee i := by
  apply mul_nonneg _ u.kp.le
  cases i with
  | zero => simp [h]
  | succ i =>
    simp only [h, Nat.succ_ne_zero,ite_false,decay,pow_succ,limit]
    have k := decay_le i
    unfold decay at k
    split <;> linarith

lemma dp (i : ℕ) : 1 ≤ u.Dsize i := Nat.one_le_pow _ _ (by have := u.two; omega)
lemma logD (i : ℕ) : log (u.Dsize i) = (u.rad i:ℝ) * log u.D := by
  unfold Dsize; push_cast; rw [log_pow]

def cap (i : ℕ) : ℝ :=
  if u.simple then (if i = 0 then 11/20 else 231/640*(6/32)^(i-1)) else 17/24*(9/32)^i

lemma caps (n : ℕ) : (∑ i ∈ range (n+1), u.cap i) ≤ 1 := by
  by_cases l : u.simple
  · rw [sum_range_succ']
    simp only [cap,ite_eq_left l, Nat.succ_ne_zero, ite_false,ite_true,Nat.add_sub_cancel,← mul_sum]
    linarith [geom (by norm_num : (0:ℝ) ≤ 6/32) (by norm_num) n]
  simp only [cap,ite_eq_right l,← mul_sum]
  linarith [geom (by norm_num : (0:ℝ) ≤ 9/32) (by norm_num) (n+1)]

lemma entropy (i : ℕ) : u.α i * log (4 * (u.Dsize i:ℝ)^2) ≤ u.K * u.cap i := by
  have hd : 0 < (u.Dsize i:ℝ) := by exact_mod_cast u.dp i
  have f : log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_lt_d9]
  rw [log_mul (by norm_num) (by positivity),log_pow,logD,K,α,cap,rad]
  have := u.pos
  by_cases l : u.simple
  · have big := (u.extra l).1
    cases i with
    | zero => simp only [ite_eq_left l,ite_true,Nat.cast_one,pow_zero,Nat.cast_ofNat]
              field_simp
              linarith
    | succ i =>
      simp only [ite_eq_left l,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,div_pow,pow_succ]
      field_simp
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n:=i)]
  simp only [ite_eq_right l,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp
  nlinarith [u.big,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n:=i)]

lemma terminal (i : ℕ) :
    u.α i * (1 + log (u.Dsize i)) ≤ u.tax * decay i * u.K := by
  have := u.pos
  rw [logD,K,α,tax,rad]
  by_cases l : u.simple
  · have big := (u.extra l).1
    simp only [ite_eq_left l]
    cases i with
    | zero =>
      simp only [ite_true,Nat.cast_one,pow_zero,decay]
      field_simp
      linarith
    | succ i =>
      have le : (6/32:ℝ)^i ≤ decay i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      rw [show decay (i+1) = decay i * (1/3) by rw [decay,decay,pow_succ]]
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 1/3))
        (by norm_num : (0:ℝ) ≤ 11/20)) (by positivity))
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,div_pow,pow_succ]
      field_simp
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6) (n:=i)]
  simp only [ite_eq_right l,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have le : (9/32:ℝ)^i ≤ decay i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have big := u.big
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 3/8)) (by positivity))
  rw [div_pow]
  field_simp
  nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n:=i)]

end Scale
end
end Half.Root
