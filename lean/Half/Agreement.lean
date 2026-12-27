import Half.Game
namespace Half
open Finset
noncomputable section

abbrev Fund (V : Type) := Finset (Sym2 V) → (V → ℝ) → ℝ
variable {V : Type}

def share (p q : V → ℝ) (i : V) := p i / (p i + q i)

lemma Pos.plus {p q : V → ℝ} (hp : Pos p) (hq : Pos q) : Pos (p + q) :=
  fun i => add_pos (hp i) (hq i)

lemma Pos.scale {p : V → ℝ} (hp : Pos p) {c : ℝ} (hc : 0 < c) : Pos (c • p) :=
  fun i => mul_pos hc (hp i)

lemma pe_scale (p : V → ℝ) (c : ℝ) (e : Sym2 V) : pe (c • p) e = c * pe p e :=
  e.inductionOn fun _ _ => (mul_add ..).symm

lemma pe_plus (p q : V → ℝ) (e : Sym2 V) : pe (p + q) e = pe p e + pe q e := by
  induction e using Sym2.inductionOn
  simp only [pe_mk, Pi.add_apply]
  ring

lemma energy_nn {p : V → ℝ} (hp : Pos p) (F : Finset (Sym2 V)) (y : V → ℝ) :
    0 ≤ energy F p y := by
  refine sum_nonneg fun e _ => ?_
  induction e using Sym2.inductionOn with
  | _ i j => exact mul_nonneg (le_min (hp i).le (hp j).le) (sq_nonneg _)

variable [DecidableEq V] [Fintype V] {X F M B : Finset (Sym2 V)}
  {u v : V} {p q : V → ℝ} {w ε K : ℝ} {A : Fund V}

/-- The two quantitative consequences of the component charges in (7). -/
structure Budget (X : Finset (Sym2 V)) (w ε K : ℝ) (A : Fund V) : Prop where
  eps : 0 < ε
  coeff : 32 ≤ K * ε^3
  initial : ∀ p, Pos p → A X p ≤ w * ∑ i, p i
  nn : ∀ F, F ⊆ X → ∀ p, Pos p → 0 ≤ A F p
  scale : ∀ F, F ⊆ X → ∀ p, Pos p → ∀ c : ℝ, 0 < c → A F (c • p) = c * A F p
  gap : ∀ F, F ⊆ X → ∀ p q, Pos p → Pos q →
    ε * energy F (p+q) (share p q) ≤ A F (p+q) - A F p - A F q
  direct : ∀ F, F ⊆ X → ∀ e ∈ F, ∀ p, Pos p →
    64 * ε * pe p e ≤ A F p - A (F.erase e) p
  dirichlet : ∀ F, F ⊆ X → ∀ u v, s(u,v) ∈ F → ∀ p, Pos p → ∀ y,
    K * (min (p u) (p v))^2 * (y u - y v)^2 ≤
      2 * (A F p - A (F.erase s(u,v)) p) * energy F p y

def bill (A : Fund V) (w : ℝ) (F M B : Finset (Sym2 V)) (p : V → ℝ) : ℝ :=
  (∑ e ∈ M, pe p e) - (∑ e ∈ B, pe p e) + A F p - w * ∑ i, p i

def Inv (A : Fund V) (w : ℝ) (F M B : Finset (Sym2 V)) :=
  ∀ p, Pos p → bill A w F M B p ≤ 0

def need (A : Fund V) (w : ℝ) (F M B : Finset (Sym2 V)) (e : Sym2 V) (p : V → ℝ) :=
  bill A w (F.erase e) M B p + pe p e

def Threat (A : Fund V) (w : ℝ) (F M B : Finset (Sym2 V)) (e : Sym2 V) (p : V → ℝ) :=
  Pos p ∧ pe p e = 1 ∧ 0 < need A w F M B e p

namespace Budget
variable (a : Budget X w ε K A) {e : Sym2 V}
include a

lemma kpos : 0 < K := pos_of_mul_pos_left (by linarith [a.coeff] : 0 < K * ε^3)
  (pow_nonneg a.eps.le _)

lemma mono (sub : F ⊆ X) (he : e ∈ F) (hp : Pos p) : A (F.erase e) p ≤ A F p := by
  have := a.eps
  have := hp.edge e
  exact sub_nonneg.mp (le_trans (by positivity) (a.direct F sub e he p hp))

lemma cap (sub : F ⊆ X) (inv : Inv A w F M B) (he : e ∈ F) (hp : Pos p) :
    need A w F M B e p ≤ pe p e - 64 * ε * pe p e := by
  have h := inv p hp
  unfold need bill
  unfold bill at h
  linarith [a.direct F sub e he p hp]

lemma bill_gap (sub : F ⊆ X) (hp : Pos p) (hq : Pos q) :
    ε * energy F (p+q) (share p q) ≤
      bill A w F M B (p+q) - bill A w F M B p - bill A w F M B q := by
  simp only [bill, pe_plus, Pi.add_apply, sum_add_distrib]
  linarith [a.gap F sub p q hp hq]

/-- The two separate bounds in (26). -/
lemma two (sub : F ⊆ X) (inv : Inv A w F M B) (he : e ∈ F)
    (hp : Threat A w F M B e p) (hq : Threat A w F M B e q) :
    energy F (p+q) (share p q) ≤ 2 / ε ∧ A F (p+q) - A (F.erase e) (p+q) ≤ 2 := by
  have add := hp.1.plus hq.1
  have pre := inv _ add
  have post := a.bill_gap (M:=M) (B:=B) ((erase_subset e F).trans sub) hp.1 hq.1
  have nn := mul_nonneg a.eps.le (energy_nn add (F.erase e) (share p q))
  have pp := hp.2.2
  have qq := hq.2.2
  unfold need at pp qq
  rw [hp.2.1] at pp
  rw [hq.2.1] at qq
  constructor
  · rw [le_div_iff₀ a.eps, mul_comm]
    apply (a.bill_gap (M:=M) (B:=B) sub hp.1 hq.1).trans
    have mp := a.mono sub he hp.1
    have mq := a.mono sub he hq.1
    unfold bill at pre pp qq ⊢
    linarith only [mp,mq,pre,pp,qq]
  · have low : -2 ≤ bill A w (F.erase e) M B (p+q) := by linarith only [nn,post,pp,qq]
    unfold bill at low pre
    linarith only [low,pre]

lemma agree (sub : F ⊆ X) (inv : Inv A w F M B) (he : s(u,v) ∈ F)
    (hp : Threat A w F M B s(u,v) p) (hq : Threat A w F M B s(u,v) q) :
    energy F (p+q) (share p q) ≤ 2 / ε ∧ |p u - q u| ≤ ε ∧ |p v - q v| ≤ ε := by
  obtain ⟨en,drop⟩ := a.two sub inv he hp hq
  let x := (p+q) u
  let z := (p+q) v
  let c := min x z
  let t := share p q u - share p q v
  have pos := hp.1.plus hq.1
  have hx : 0 < x := pos u
  have hz : 0 < z := pos v
  have ep : p u + p v = 1 := hp.2.1
  have eq : q u + q v = 1 := hq.2.1
  have sum : x + z = 2 := by simp only [x,z,Pi.add_apply]; linarith
  have prod : x * z ≤ 2 * c := by
    unfold c
    rcases le_total x z with h|h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have id : p u - q u = x*z*t := by
    change p u - q u = x*z*(p u / x - p v / z)
    field_simp
    simp only [x,z,Pi.add_apply]
    linear_combination q u * ep - p u * eq
  have main : K * c^2 * t^2 ≤ 4 * (2 / ε) := by
    apply (a.dirichlet F sub u v he _ pos (share p q)).trans
    exact mul_le_mul (by linarith only [drop]) en (energy_nn pos _ _) (by norm_num)
  have est : (p u - q u)^2 ≤ ε^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos a.kpos a.eps)
    calc
      _ = K * ε * ((x*z)^2 * t^2) := by rw [id, mul_pow (x*z)]
      _ ≤ K * ε * ((2*c)^2 * t^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) prod _) (sq_nonneg _)) (mul_pos a.kpos a.eps).le
      _ = (4 * ε) * (K * c^2 * t^2) := by ring
      _ ≤ (4 * ε) * (4 * (2 / ε)) :=
        mul_le_mul_of_nonneg_left main (by have := a.eps; positivity)
      _ = 32 := by have := a.eps; field_simp; ring
      _ ≤ _ := by linarith only [a.coeff]
  have hu : |p u - q u| ≤ ε := (sq_le_sq₀ (abs_nonneg _) a.eps.le).mp (by rwa [sq_abs])
  exact ⟨en,hu,by rw [show p v - q v = -(p u - q u) by linarith, abs_neg]; exact hu⟩

end Budget
end
end Half
