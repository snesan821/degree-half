import Half.Value

/-! Maker's exponential potential on boards in which two labels share few vertices.
This is Beck, Combinatorial Games: Tic-Tac-Toe Theory, Theorem 16.4, in the form
"Breaker cannot keep every lead at most `k` after every round". -/
namespace Half.Root.Expo
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {H : E → Finset V} {M B : Finset E} {e f : E} {ε : ℝ}

/-- The weight of a vertex. -/
def wt (ε : ℝ) (H : E → Finset V) (M B : Finset E) (v : V) : ℝ :=
  (1+ε)^(degree H M v) * (1-ε)^(degree H B v)

/-- The potential. -/
def pot (ε : ℝ) (H : E → Finset V) (M B : Finset E) : ℝ := ∑ v, wt ε H M B v

/-- The weight of a label. -/
def gain (ε : ℝ) (H : E → Finset V) (M B : Finset E) (e : E) : ℝ := ∑ v ∈ H e, wt ε H M B v

omit [Fintype V] in
lemma degree_insert (H : E → Finset V) (he : e ∉ M) (v : V) :
    degree H (insert e M) v = degree H M v + (if v ∈ H e then 1 else 0) := by
  have k : e ∉ M.filter (fun a => v ∈ H a) := fun m => he (mem_filter.mp m).1
  by_cases h : v ∈ H e <;> simp [degree,filter_insert,h,card_insert_of_notMem k]

omit [Fintype V] in
lemma wt_maker (he : e ∉ M) (v : V) :
    wt ε H (insert e M) B v = wt ε H M B v * (if v ∈ H e then 1+ε else 1) := by
  unfold wt
  rw [degree_insert H he]
  split_ifs
  · rw [pow_succ]; ring
  · simp

omit [Fintype V] in
lemma wt_breaker (hf : f ∉ B) (v : V) :
    wt ε H M (B ∪ {f}) v = wt ε H M B v * (if v ∈ H f then 1-ε else 1) := by
  unfold wt
  rw [union_singleton,degree_insert H hf]
  split_ifs
  · rw [pow_succ]; ring
  · simp

omit [Fintype V] [DecidableEq E] in
lemma wt_nonneg (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (v : V) : 0 ≤ wt ε H M B v :=
  mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

lemma wt_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {a b k : ℕ} (h : a ≤ b + k) :
    (1+ε)^a * (1-ε)^b ≤ (1+ε)^k * (1-ε^2)^b := by
  calc (1+ε)^a * (1-ε)^b ≤ (1+ε)^(b+k) * (1-ε)^b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) h) (pow_nonneg (by linarith) _)
    _ = (1+ε)^k * (1-ε^2)^b := by
        rw [pow_add,show (1:ℝ)-ε^2 = (1+ε)*(1-ε) by ring,mul_pow]; ring

/-- One round: Maker takes a heaviest label `e`, Breaker any other label `f`. -/
lemma round_bound (h0 : 0 ≤ ε) (_h1 : ε ≤ 1) (he : e ∉ M) (hf : f ∉ B) (Q : ℝ) (lam : ℕ)
    (hQ : ∀ v, wt ε H M B v ≤ Q) (hQ0 : 0 ≤ Q) (hcap : (H e ∩ H f).card ≤ lam)
    (hmax : gain ε H M B f ≤ gain ε H M B e) :
    pot ε H M B - ε^2 * lam * Q ≤ pot ε H (insert e M) (B ∪ {f}) := by
  have point : ∀ v, wt ε H (insert e M) (B ∪ {f}) v =
      wt ε H M B v + ε * (if v ∈ H e then wt ε H M B v else 0)
        - ε * (if v ∈ H f then wt ε H M B v else 0)
        - ε^2 * (if v ∈ H e ∩ H f then wt ε H M B v else 0) := by
    intro v
    rw [wt_breaker hf,wt_maker he]
    by_cases a : v ∈ H e <;> by_cases b : v ∈ H f <;> simp [a,b] <;> ring
  have total : pot ε H (insert e M) (B ∪ {f}) =
      pot ε H M B + ε * gain ε H M B e - ε * gain ε H M B f
        - ε^2 * ∑ v ∈ H e ∩ H f, wt ε H M B v := by
    unfold pot gain
    rw [sum_congr rfl fun v _ => point v]
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter]
  have small : ∑ v ∈ H e ∩ H f, wt ε H M B v ≤ lam * Q := by
    have s := sum_le_card_nsmul (H e ∩ H f) (wt ε H M B) Q fun v _ => hQ v
    rw [nsmul_eq_mul] at s
    exact s.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) hQ0)
  rw [total]
  have e2 : 0 ≤ ε^2 := sq_nonneg ε
  nlinarith [mul_le_mul_of_nonneg_left small e2,mul_le_mul_of_nonneg_left hmax h0]

omit [DecidableEq E] in
/-- Sum of the sizes of the labels. -/
lemma size_sum (H : E → Finset V) (X : Finset E) :
    ∑ e ∈ X, (H e).card = ∑ v, degree H X v := by
  have a : ∀ e, (H e).card = ∑ v : V, if v ∈ H e then 1 else 0 := by
    intro e; simp
  have b : ∀ v, degree H X v = ∑ e ∈ X, if v ∈ H e then 1 else 0 := by
    intro v; simp [degree]
  rw [sum_congr rfl fun e _ => a e,sum_comm,sum_congr rfl fun v _ => (b v).symm]

/-- **Beck's bound.** Every vertex lies in exactly `d` labels, every label has at least `r`
vertices and two labels share at most `lam` vertices. If the inequality `key` holds for some
`0 < ε < 1`, Breaker cannot keep every lead at most `k` after every round. -/
theorem no_keep (d r lam k : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) [Nonempty V]
    (H : E → Finset V) (X : Finset E) (deg : ∀ v, degree H X v = d)
    (rank : ∀ e ∈ X, r ≤ (H e).card)
    (pair : ∀ e ∈ X, ∀ f ∈ X, e ≠ f → (H e ∩ H f).card ≤ lam) (hr : 0 < r)
    (key : (1+ε)^k * (ε^2 * lam * d / (2*r) + (1-ε^2)^((d-k)/2)) < 1) :
    ¬ Keeps (fun _ M B => ∀ v, (degree H M v : ℝ) - degree H B v ≤ k) X ∅ ∅ := by
  intro hK
  have e0 : (0:ℝ) ≤ ε := h0.le
  have e1 : ε ≤ 1 := h1.le
  have Q0 : (0:ℝ) ≤ (1+ε)^k := pow_nonneg (by linarith) _
  have sq1 : (0:ℝ) ≤ 1-ε^2 := by nlinarith
  have sq2 : (1:ℝ)-ε^2 ≤ 1 := by nlinarith
  have light : ∀ M B : Finset E, (∀ v, (degree H M v : ℝ) - degree H B v ≤ k) →
      ∀ v, wt ε H M B v ≤ (1+ε)^k * (1-ε^2)^(degree H B v) := by
    intro M B ok v
    have le : degree H M v ≤ degree H B v + k := by
      have := ok v
      have : (degree H M v : ℝ) ≤ ((degree H B v + k : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact wt_le e0 e1 le
  have main : ∀ F M B, Keeps (fun _ M B => ∀ v, (degree H M v : ℝ) - degree H B v ≤ k) F M B →
      Position X F M B →
      (Fintype.card V : ℝ) - ε^2 * lam * (1+ε)^k * B.card ≤ pot ε H M B →
      ∃ M' B', Position X ∅ M' B' ∧ (∀ v, (degree H M' v : ℝ) - degree H B' v ≤ k) ∧
        (Fintype.card V : ℝ) - ε^2 * lam * (1+ε)^k * B'.card ≤ pot ε H M' B' := by
    intro F M B h
    induction h with
    | @intro F M B now R legal _ ih =>
      intro pos inv
      rcases F.eq_empty_or_nonempty with rfl|ne
      · exact ⟨M,B,pos,now,inv⟩
      obtain ⟨e,he,emax⟩ := exists_max_image F (gain ε H M B) ne
      have eM : e ∉ M := fun m => disjoint_left.mp pos.fm he m
      have sub : ∀ a ∈ F, a ∈ X := by
        intro a ha
        rw [← pos.all]
        simp [ha]
      apply ih e he (pos.next he (legal e he))
      rcases legal e he with ⟨_,rr⟩|⟨f,hf,rr⟩
      · rw [rr,union_empty]
        refine inv.trans (sum_le_sum fun v _ => ?_)
        rw [wt_maker eM]
        have w := wt_nonneg (H:=H) (M:=M) (B:=B) e0 e1 v
        split_ifs
        · nlinarith
        · simp
      · rw [rr]
        have fF : f ∈ F := (mem_erase.mp hf).2
        have fe : f ≠ e := (mem_erase.mp hf).1
        have fB : f ∉ B := fun m => disjoint_left.mp pos.fb fF m
        have cardB : (B ∪ {f}).card = B.card + 1 := by
          rw [union_singleton,card_insert_of_notMem fB]
        have hQ : ∀ v, wt ε H M B v ≤ (1+ε)^k := by
          intro v
          refine (light M B now v).trans ?_
          have : (1-ε^2)^(degree H B v) ≤ (1:ℝ) := pow_le_one₀ sq1 sq2
          nlinarith
        have rb := round_bound e0 e1 eM fB ((1+ε)^k) lam hQ Q0
          (pair e (sub e he) f (sub f fF) (Ne.symm fe)) (emax f fF)
        rw [cardB]
        push_cast
        nlinarith
  obtain ⟨M',B',pos,ok,inv⟩ := main X ∅ ∅ hK (begin_play X) (by simp [pot,wt,degree])
  -- the end of the game
  have fin : ∀ v, wt ε H M' B' v ≤ (1+ε)^k * (1-ε^2)^((d-k)/2) := by
    intro v
    refine (light M' B' ok v).trans (mul_le_mul_of_nonneg_left ?_ Q0)
    have s := pos.split (H:=H) v
    rw [deg] at s
    have le : degree H M' v ≤ degree H B' v + k := by
      have := ok v
      have : (degree H M' v : ℝ) ≤ ((degree H B' v + k : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact pow_le_pow_of_le_one sq1 sq2 (by omega)
  have upper : pot ε H M' B' ≤ Fintype.card V * ((1+ε)^k * (1-ε^2)^((d-k)/2)) := by
    have s := sum_le_card_nsmul univ (wt ε H M' B') _ fun v _ => fin v
    rw [nsmul_eq_mul,card_univ] at s
    exact s
  have half : 2 * B'.card ≤ X.card := by
    have c := pos.count
    have u : X.card = M'.card + B'.card := by
      rw [← pos.all,empty_union,card_union_of_disjoint pos.mb]
    omega
  have sizes : r * X.card ≤ Fintype.card V * d := by
    have s := size_sum H X
    rw [sum_congr rfl fun v _ => deg v,sum_const,card_univ,smul_eq_mul] at s
    rw [← s,mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun e he => rank e he
  have n0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have r0 : (0:ℝ) < r := by exact_mod_cast hr
  have half' : (2:ℝ) * B'.card ≤ X.card := by exact_mod_cast half
  have sizes' : (r:ℝ) * X.card ≤ Fintype.card V * d := by exact_mod_cast sizes
  -- B'.card ≤ N d / (2 r)
  have bcard : (B'.card : ℝ) ≤ Fintype.card V * d / (2*r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have c0 : (0:ℝ) ≤ ε^2 * lam * (1+ε)^k := by positivity
  have chain : (Fintype.card V : ℝ) - ε^2 * lam * (1+ε)^k * (Fintype.card V * d / (2*r)) ≤
      Fintype.card V * ((1+ε)^k * (1-ε^2)^((d-k)/2)) := by
    have := mul_le_mul_of_nonneg_left bcard c0
    linarith
  have fact : (Fintype.card V : ℝ) * ((1+ε)^k * (ε^2 * lam * d / (2*r) + (1-ε^2)^((d-k)/2)))
      < Fintype.card V * 1 := mul_lt_mul_of_pos_left key n0
  have same : (Fintype.card V : ℝ) * ((1+ε)^k * (ε^2 * lam * d / (2*r) + (1-ε^2)^((d-k)/2))) =
      ε^2 * lam * (1+ε)^k * (Fintype.card V * d / (2*r)) +
      Fintype.card V * ((1+ε)^k * (1-ε^2)^((d-k)/2)) := by
    field_simp
  linarith

end
end Half.Root.Expo
