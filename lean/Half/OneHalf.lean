import Half.Charges
import Half.Electrical
import Half.Strategy
import Half.Voltage

namespace Half
open Finset Par
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

def reserve (d : ℕ) (B J : Fund V) (F : Finset (Sym2 V)) (p : V → ℝ) :=
  64 * eps d * (∑ e ∈ F, pe p e) + (∑ i, remain F p i) +
    eps d * (∑ e ∈ F, entropy p e) + K d * B F p + J F p

/-- On deletion each of the four indicated payments is available separately. -/
lemma payments {d : ℕ} (hd : 47 ≤ Real.log d) {B : Fund V} {X : Finset (Sym2 V)}
    (b : Board d X) (p : V → ℝ) (hp : Pos p) {F : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ F) (mono : B (F.erase e) p ≤ B F p) :
    let J := (original X b hd).J
    let A := reserve d B J
    let Y := F.erase e
    64*eps d*pe p e + (J F p - J Y p) ≤ A F p - A Y p ∧
    (∑ i, remain F p i) - (∑ i, remain Y p i) ≤ A F p - A Y p ∧
    K d * (B F p - B Y p) ≤ A F p - A Y p := by
  have ep := eps_pos hd
  have kp : 0 < K d := pow_pos (t_pos (d_pos hd)) _
  have direct := mul_pos (by positivity : 0 < 64*eps d) (hp.edge e)
  have edges := congrArg (fun z => 64*eps d*z) (sum_erase_add F (pe p) he)
  have live := sum_le_sum (s:=univ) (fun i _ => rem_mono hp (erase_subset e F) i)
  have ent := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (erase_subset e F) (fun f _ _ => ent_nn hp f)) ep.le
  have el := mul_le_mul_of_nonneg_left mono kp.le
  have part := (original X b hd).J_erase hd hp he
  dsimp only [reserve]
  constructor
  · linarith only [edges,live,ent,el]
  constructor <;> linarith only [edges,live,ent,el,direct,part]

theorem large_boards : LargeBoards := by
  intro d h2 hw V _ _ X b
  have hd : 47 ≤ Real.log d := le_of_not_gt fun h => hw.not_ge (trivial_range h2 h.le)
  have ep := eps_pos hd
  have kp : 0 < K d := pow_pos (t_pos (d_pos hd)) _
  obtain ⟨B,hB⟩ := electrical (V:=V) d (by omega)
  let U := original X b hd
  let A := reserve d B U.J
  have pay : Payments X (eps d) A U.J := by
    constructor
    · intro F sub e
      induction e using Sym2.inductionOn with
      | _ u v =>
        intro he p hp
        have mon := ((hB F (b.sub sub) p hp).2.2.2.2 u v he).1
        exact (payments hd b p hp he mon).1
    intro F sub u v he p hp
    have mon := ((hB F (b.sub sub) p hp).2.2.2.2 u v he).1
    exact (ends hp (b.sub sub) he).trans (payments hd b p hp he mon).2.1
  refine ⟨eps d,K d,A,U.J,region d,?_,pay,Rows.accuracy hd b,voltage hd b⟩
  refine ⟨ep,K_eps hd,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have mass : 0 ≤ ∑ j, p j := sum_nonneg fun j _ => (hp j).le
    have pr := degree_cost b (fun i => (hp i).le)
    have edge := mul_le_mul_of_nonneg_left pr ep.le
    have live := sum_le_sum (s:=univ) (fun i _ => rem_le hp X i)
    have ent := mul_le_mul_of_nonneg_left ((sum_le_sum (s:=X) (fun e _ => ent_le hp e)).trans pr) ep.le
    have el : K d * B X p ≤ eps d * d / 4 * ∑ j, p j := (mul_le_mul_of_nonneg_left (hB X b p hp).2.1 kp.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (K_cost hd) mass)
    have init := Rows.J_upper b hd hp X
    have w : bound d = W d := (W_eq d).symm
    rw [w,W]
    dsimp only [A,reserve,U]
    linarith only [edge,live,ent,el,init,mul_le_mul_of_nonneg_right (eps_d hd) mass,mass]
  · intro F sub p hp
    have x := (hB F (b.sub sub) p hp).1
    have j := U.J_nn hd hp F
    have r := sum_nonneg (s:=F) (fun e _ => (hp.edge e).le)
    have l := sum_nonneg (s:=univ) (fun i _ => rem_nn hp F i)
    have g := sum_nonneg (s:=F) (fun e _ => ent_nn hp e)
    unfold A reserve
    positivity
  · intro F sub p hp c hc
    have scal : B F (c • p) = c * B F p := (hB F (b.sub sub) p hp).2.2.1 c hc
    simp only [A,reserve,pe_scale,rem_scale,ent_scale hp hc,← mul_sum,scal,U.J_scale hd hp hc]
    ring
  · intro F sub p q hp hq
    have g := mul_le_mul_of_nonneg_left (ent_gap hp hq F) ep.le
    have el : K d * (B F p + B F q) ≤ K d * B F (p+q) :=
      mul_le_mul_of_nonneg_left ((hB F (b.sub sub) p hp).2.2.2.1 q hq) kp.le
    simp only [A,reserve,pe_plus,rem_plus,sum_add_distrib]
    linarith only [g,el,U.J_plus hd hp hq F]
  · intro F sub e he p hp
    exact (le_add_of_nonneg_right (sub_nonneg.mpr (U.J_erase hd hp he))).trans
      (pay.part F sub e he p hp)
  intro F sub u v he p hp y
  obtain ⟨mon,dir⟩ := (hB F (b.sub sub) p hp).2.2.2.2 u v he
  have le := (payments hd b p hp he mon).2.2
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (dir y) kp.le).trans
  calc
    _ = 2 * (K d * (B F p - B (F.erase s(u,v)) p)) * energy F p y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le zero_le_two) (energy_nn hp _ _)

end
end Half

theorem one_half : Half.Target := Half.conditional_strategy Half.large_boards

