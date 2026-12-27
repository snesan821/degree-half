import Half.Rank
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Theorem 1 (a) of the paper with the precise bound. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E] {d : ℕ}
  {H : E → Finset V} {Y : Finset E}

def graphWidth (d : ℕ) : ℝ :=
  min (d:ℝ) (43/4*√((d:ℝ)*log ((d:ℝ)+1)) + 147/2*log ((d:ℝ)+1))

lemma graph_budget {L x : ℝ} (big : 7 ≤ L) (large : 309/20 ≤ x) :
    (6+14/3)*(4*L/(8/(x+45/4))) + 2 + 27/40*(8/(x+45/4))*(x^2*L) ≤
      (1-27/40*(8/(x+45/4)))*(43/4*(x*L) + 147/2*L) := by
  have : 0 < x+45/4 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ x),big,
    mul_nonneg (sq_nonneg (x-309/20)) (by linarith : 0 ≤ L)]

lemma log_at_least {n : ℕ} {x : ℝ} (l : (11/4:ℝ)^n ≤ x) : (n:ℝ) ≤ log x := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) l
  rw [le_log_iff_exp_le xp,← mul_one (n:ℝ),exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 11/4) n).trans l

theorem simple_lead (hd : 2 ≤ d) (simple : Scale.Simple H Y) (deg : ∀ v, degree H Y v ≤ d) :
    Lead H Y (graphWidth d) := by
  unfold graphWidth
  rw [min_def]
  split
  · exact easy deg
  rename_i h
  push Not at h
  let D := d+1
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ed : (D:ℝ) = d+1 := by simp [D]
  have three : (3:ℝ) ≤ D := by exact_mod_cast (show 3 ≤ D by unfold D; omega)
  have lp : 1 ≤ log D := by
    simpa using log_at_least (n:=1) (x:=(D:ℝ)) (by linarith)
  have l : 0 < log D := by linarith
  let k := √((d:ℝ)*log D)
  let x := k / log D
  have xp : 0 < x := by unfold x k; positivity
  have val : x*log D = k := div_mul_cancel₀ _ l.ne'
  have square : x^2 * log D = d := by
    unfold x k
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  rw [← ed] at h ⊢
  change 43/4*k + _ < _ at h
  have large : 309/20 ≤ x := by
    by_contra! bad
    have k' := mul_neg_of_neg_of_pos (sub_neg.mpr bad) (show 0 < x + 47/10 by linarith)
    linarith only [mul_neg_of_neg_of_pos k' l,h,val,square,l]
  have r : (309/20)^2 * log D ≤ (d:ℝ) := by rw [← square]; gcongr
  have five : 5 ≤ log D := by
    have a := log_at_least (n:=5) (x:=(D:ℝ)) (by linarith)
    norm_num at a; exact a
  have seven : 7 ≤ log D := by
    have a := log_at_least (n:=7) (x:=(D:ℝ)) (by linarith)
    norm_num at a; exact a
  have more : 36/5 ≤ log D := by
    have d0 : (1600:ℝ) ≤ D := by linarith
    have a := log_at_least (n:=36) (x:=(D:ℝ)^5)
      (le_trans (by norm_num : (11/4:ℝ)^36 ≤ 1600^5) (by gcongr))
    rw [log_pow] at a
    push_cast at a
    linarith
  have lt : 8/(x+45/4) ≤ 3/10 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let u : Scale := ⟨D,by unfold D; omega,by linarith,8/(x+45/4),by positivity,
    by linarith,true,fun _ => ⟨more,lt⟩⟩
  have rank (e) (he : e ∈ Y) : (H e).card ≤ 2 := by
    obtain ⟨i,j,n,eq⟩ := simple.1 _ he
    simp [eq,n]
  have b : Bounded u (shadow H Y) := fun v => by
    change _ ≤ d+1
    simpa using shadow_size rank deg v
  apply u.win H _ b (local_shadow _ _) (fun _ => simple) deg
  have a := graph_budget seven large
  rw [square,val] at a
  exact a

def ends (e : Sym2 V) := univ.filter fun v => v ∈ e

lemma ends_eq (i j : V) : ends s(i,j) = {i,j} := by ext; simp [ends]

lemma graph_simple (G : SimpleGraph V) [DecidableRel G.Adj] :
    Scale.Simple ends G.edgeFinset := by
  constructor
  · intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      exact ⟨i,j,(SimpleGraph.mem_edgeFinset.mp he).ne,ends_eq ..⟩
  intro e _ f _ eq
  induction e using Sym2.inductionOn with
  | _ i j =>
    induction f using Sym2.inductionOn with
    | _ a b =>
      rw [ends_eq,ends_eq] at eq
      have k (x : V) : (x=i ∨ x=j) ↔ (x=a ∨ x=b) := by
        simpa using (show x ∈ ({i,j}:Finset V) ↔ x ∈ ({a,b}:Finset V) by rw [eq])
      have := And.intro (k i) (k j)
      have := And.intro (k a) (k b)
      exact Sym2.eq_iff.mpr (by grind)

theorem degree_graph (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ d) : Lead ends G.edgeFinset (graphWidth d) := by
  apply simple_lead hd (graph_simple G)
  intro v
  simpa [degree,ends,← G.incidenceFinset_eq_filter] using deg v

end
end Half.Root
