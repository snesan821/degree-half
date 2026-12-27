import Half.Restrict
namespace Half
open Finset Par Real
noncomputable section
variable {V : Type} [DecidableEq V] {d m k : ℕ} {F : Finset (Sym2 V)} {C S : Finset V}
  {p x : V → ℝ} {s : Ratios V}

omit [DecidableEq V] in
lemma entropy_card (hp : Pos p) (ne : S.Nonempty) :
    ∑ j ∈ S, -(p j * log (p j / ∑ k ∈ S, p k)) ≤ log S.card * ∑ j ∈ S, p j := by
  let P := ∑ j ∈ S, p j
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast ne.card_pos
  have hP : 0 < P := hp.total ne
  calc
    _ ≤ ∑ j ∈ S, (log S.card * p j + (P / S.card - p j)) := by
      refine sum_le_sum fun j _ => ?_
      have h := hp j
      have b := log_le_sub_one_of_pos (by positivity : 0 < P / S.card / p j)
      rw [log_div (by positivity) h.ne',log_div hP.ne' hn.ne'] at b
      have q := mul_le_mul_of_nonneg_right b h.le
      rw [sub_mul _ 1,div_mul_cancel₀ _ h.ne'] at q
      change -(p j * log (p j/P)) ≤ _
      rw [log_div h.ne' hP.ne']
      linarith
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        mul_div_cancel₀ _ hn.ne']
      simp [P]

namespace Rows
variable (U : Rows V d)

lemma top_bound (hd : 47 ≤ log d) (ok : Valid d s) (hx : ∀ j ∈ C, 0 ≤ x j) :
    U.top F C s m x ≤ a d (m+1) * ∑ j ∈ C, x j := by
  have zero : ∀ j ∈ C, U.forecast C s m (fun _ => 0) j = 0 := by
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      rw [forecast]
      have e : U.step C s (m+1) (fun _ => 0) = fun _ => 0 := by
        funext i; simp [step,mass]
      rwa [e]
  have up (j : V) (hj : j ∈ C) : U.forecast C s m x j ≤ L d (m+1) * ∑ j ∈ C, x j := by
    have h := U.influence ok m (fun _ => 0) x j hj
    rw [zero j hj,zero_add,change] at h
    simpa only [sub_zero,show (∑ k ∈ C, max 0 (x k)) = ∑ k ∈ C, x k from
      sum_congr rfl (fun k hk => max_eq_right (hx k hk))] using h
  have nn := sum_nonneg hx
  refine peak_le (mul_nonneg (a_pos hd _).le nn) fun e => ?_
  induction e using Sym2.inductionOn with
  | _ i j =>
    intro he
    have k := (mem_internal.mp he).2
    rw [pe_mk]
    linarith only [up i (k i (by simp)), up j (k j (by simp)),
      mul_le_mul_of_nonneg_right (two_L_le_a hd (m+1)) nn]

lemma fresh (hd : 47 ≤ log d) (hp : Pos p) (ok : Valid d s)
    (ne : S.Nonempty) (size : S.card ≤ D d (k+1)) :
    terms d k S p p + U.top F S s k p ≤
      a d (k+1) * (2+A d (k+1)) * ∑ j ∈ S, p j := by
  have h := (entropy_card hp ne).trans (mul_le_mul_of_nonneg_right
    (log_le_log (by exact_mod_cast ne.card_pos) (by exact_mod_cast size :
      (S.card : ℝ) ≤ D d (k+1))) (hp.total ne).le)
  have ht := U.top_bound (F:=F) (m:=k) hd ok (fun j (_ : j ∈ S) => (hp j).le)
  unfold terms terminal A
  rw [← mul_sum,sum_sub_distrib]
  rw [sum_neg_distrib] at h
  linarith only [ht,mul_le_mul_of_nonneg_left h (a_pos hd (k+1)).le]

lemma split_charge (hd : 47 ≤ log d) (hp : Pos p) (ok : Feasible d C p s x)
    (ne : S.Nonempty) (sub : S ⊆ C) (le : k ≤ m) (size : S.card ≤ D d (k+1)) :
    U.charge F S p k s p + U.charge F (C \ S) p m s (restrict (C \ S) p x) ≤
      U.charge F C p m s x + a d (k+1) * (2+A d (k+1)) * ∑ j ∈ S, p j := by
  have r := U.rates_split hd hp ok.1 sub le
  have t := terms_restrict (m:=m) hd hp ok (sdiff_subset : C \ S ⊆ C)
  have h := U.top_restrict (F:=F) (S:=C \ S) (x:=restrict (C \ S) p x) ok.1 sdiff_subset
    (fun j hj => (ok.2 j hj).1.le) (fun _ _ => min_le_left _ _) m
  unfold charge
  linarith only [r,t,h,U.fresh (F:=F) hd hp ok.1 ne size]

end Rows
end
end Half
