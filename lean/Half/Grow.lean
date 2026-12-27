import Half.Scales

/-! The numerical part of Lemma 10 of the paper: how a mass grows over the steps of one scale. -/

namespace Half.Root.Scale
open Finset Real
noncomputable section

variable (u : Scale)
def start : ℕ → ℕ
  | 0 => 1
  | j+1 => u.rad j
def pace : ℕ := if u.simple then 4 else 9
def span : ℕ := if u.simple then 21 else 28
def increment : ℝ := if u.simple then 29/100 else 21/100
def steps : ℕ → ℕ
  | 0 => if u.simple then 0 else 4
  | j+1 => u.span * u.pace^j

lemma more (i : ℕ) : u.start (i+1) + u.steps (i+1) + u.start (i+1) ≤ u.rad (i+1) := by
  simp only [rad,start,steps,span,pace]
  split
  · cases i with
    | zero => norm_num
    | succ i =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,pow_succ]
      have le : 4^i ≤ (6:ℕ)^i := Nat.pow_le_pow_left (by decide) _
      omega
  rw [pow_succ]
  omega

lemma fit_steps (i : ℕ) : u.start i + u.steps i ≤ u.rad i := by
  cases i with
  | zero => simp only [start,steps,rad]; split <;> norm_num
  | succ i => have := u.more i; omega

def gain (i : ℕ) := 4*decay i - u.err i

lemma rate (j : ℕ) :
    u.increment / (u.pace:ℝ)^j * (1 + u.h (j+1) + u.err (j+1)) ≤ u.gain (j+1) := by
  have pp : 0 < u.pace := by unfold pace; split <;> decide
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (u.pace:ℝ)^j)]
  cases j with
  | zero =>
    simp only [increment,pace,gain,h,limit,err,decay]
    split <;> norm_num
  | succ j =>
    by_cases z : j = 0
    · subst j; simp only [increment,pace,gain,h,limit,err,decay]; split <;> norm_num
    have eq : decay (j+1+1)*(u.pace:ℝ)^(j+1) = 1/3*((1/3:ℝ)*u.pace)^(j+1) := by
      rw [decay,pow_succ',mul_assoc,mul_pow]
    have big : (1/3*(u.pace:ℝ))^2 ≤ ((1/3:ℝ)*u.pace)^(j+1) :=
      pow_le_pow_right₀ (by unfold pace; split <;> norm_num) (by omega)
    have nn := decay_pos (j+1+1)
    simp only [increment,pace,gain,h,limit,err,Nat.succ_ne_zero,ite_false] at eq big ⊢
    split_ifs at eq big ⊢ <;> push_cast at * <;> linarith

lemma power (j : ℕ) :
    (200:ℝ) ≤ (1+u.increment / (u.pace:ℝ)^j)^u.steps (j+1) := by
  have pp : 0 < u.pace := by unfold pace; split <;> decide
  have ip : 0 < u.increment := by unfold increment; split <;> norm_num
  have l := one_add_mul_le_pow (a:=u.increment / (u.pace:ℝ)^j) (by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (u.pace^j)
  rw [steps,mul_comm,pow_mul]
  have c : (200:ℝ) ≤ (1+u.increment)^u.span := by
    unfold increment span; split <;> norm_num
  apply c.trans
  apply pow_le_pow_left₀ (by positivity)
  push_cast at l
  rwa [mul_div_cancel₀ _ (by positivity)] at l

variable {u}
/-- The auxiliary quantity may contain entropy. Only its two mass bounds matter. -/
lemma amplify {i : ℕ} {P W : ℕ → ℝ} {b : ℝ} (base : u.simple → i ≠ 0) (bp : 0 ≤ b)
    (init : b ≤ P 0)
    (lo : ∀ a, (u.h i + u.err i)*P a ≤ W a)
    (hi : ∀ a, W a ≤ (1 + u.h i + u.err i)*P a)
    (st : ∀ a, a < u.steps i → W a + u.gain i*P a ≤ W (a+1)) :
    128*b ≤ P (u.steps i) := by
  cases i with
  | zero =>
    have n : u.simple = false := Bool.eq_false_iff.mpr (fun s => base s rfl)
    norm_num [steps,gain,h,err,decay,n] at lo hi st ⊢
    linarith only [lo 0,hi 4,hi 1,hi 2,hi 3,st 0 (by decide),st 1 (by decide),
      st 2 (by decide),st 3 (by decide),init,bp]
  | succ j =>
    let q := u.increment / (u.pace:ℝ)^j
    have qp : 0 < q := by unfold q increment pace; split <;> positivity
    have one : 2 ≤ u.h (j+1) + u.err (j+1) := by
      simp only [h,err,limit,Nat.succ_ne_zero,ite_false,
        show decay (j+1) = decay j * (1/3) by rw [decay,decay,pow_succ]]
      split <;> linarith [decay_le j]
    have w : (u.h (j+1) + u.err (j+1))*b ≤ W 0 :=
      (mul_le_mul_of_nonneg_left init (by linarith)).trans (lo 0)
    have go (a : ℕ) (ha : a ≤ u.steps (j+1)) :
        (1+q)^a*((u.h (j+1) + u.err (j+1))*b) ≤ W a := by
      induction a with
      | zero => simpa
      | succ a ih =>
        have ih' := ih (by omega)
        have nn := le_trans (mul_nonneg (by positivity) (mul_nonneg (by linarith) bp)) ih'
        have pp : 0 ≤ P a := nonneg_of_mul_nonneg_right (nn.trans (hi a)) (by linarith)
        have r := mul_le_mul_of_nonneg_right (u.rate j) pp
        change q * _ * _ ≤ _ at r
        rw [pow_succ',mul_assoc]
        linarith only [r,st a ha, mul_le_mul_of_nonneg_left (hi a) qp.le,
          mul_le_mul_of_nonneg_left ih' (by positivity : 0 ≤ 1+q)]
    have val := go _ le_rfl
    have power : (200:ℝ) ≤ (1+q)^u.steps (j+1) := u.power j
    have pos := mul_le_mul_of_nonneg_right power
      (mul_nonneg (by linarith : 0 ≤ u.h (j+1) + u.err (j+1)) bp)
    have endp := hi (u.steps (j+1))
    have ratio : 128*(1 + u.h (j+1) + u.err (j+1)) ≤ 200*(u.h (j+1) + u.err (j+1)) := by linarith
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1 + u.h (j+1) + u.err (j+1))
    linarith only [mul_le_mul_of_nonneg_right ratio bp,pos,val,endp]

end
end Half.Root.Scale
