import Half.Board

/-! The weighted sum `H` of the charges at all scales, here called `Pool`. -/

namespace Half.Root.Scale
open Finset Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ} (u : Scale)
  {X : Dep V} {p x q : V → ℝ} {C S A B : Finset V}

abbrev Labels (V : Type) := ℕ → V → ℝ

def Pool (X : Dep V) (C : Finset V) (p : V → ℝ) :=
  ∑ i ∈ range (Fintype.card V + 1), u.α i * (graph u X i).L C p

def billZ (C : Finset V) (p : V → ℝ) (z : Labels V) :=
  ∑ i ∈ range (Fintype.card V + 1), u.α i * cost C p (z i)

def Fit (X : Dep V) (C : Finset V) (x : V → ℝ) (z : Labels V) :=
  ∀ i, ∃ S, C ⊆ S ∧ (graph u X i).MinAt S x (z i)

lemma Pool_nn (X : Dep V) (C : Finset V) (hp : Pos p) : 0 ≤ u.Pool X C p :=
  sum_nonneg fun i _ => mul_nonneg (u.ap i).le ((graph u X i).L_nn C hp)

lemma Pool_plus (X : Dep V) (C : Finset V) (hp : Pos p) (hq : Pos q) :
    u.Pool X C p + u.Pool X C q ≤ u.Pool X C (p+q) := by
  unfold Pool
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((graph u X i).L_plus C hp hq) (u.ap i).le

lemma Pool_scale (X : Dep V) (C : Finset V) (hp : Pos p) {c : ℝ} (hc : 0 < c) :
    u.Pool X C (c • p) = c * u.Pool X C p := by
  unfold Pool
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [(graph u X i).L_scale C hp hc,mul_left_comm]

lemma Pool_upper (b : Bounded u X) (C : Finset V) (hp : Pos p) :
    u.Pool X C p ≤ u.K*(∑ j ∈ C, p j) := by
  have nn : 0 ≤ ∑ j ∈ C, p j := sum_nonneg fun _ _ => (hp _).le
  have a (i : ℕ) : u.α i * (graph u X i).L C p ≤ u.K*u.cap i*(∑ j ∈ C, p j) := by
    have bd := (graph u X i).L_upper (Nat.one_le_pow _ _ (u.dp i)) (graph_size b i) C hp
    apply (mul_le_mul_of_nonneg_left bd (u.ap i).le).trans
    rw [← mul_assoc,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (u.entropy i) nn
  apply (sum_le_sum (s:=range (Fintype.card V+1)) (fun i _ => a i)).trans
  rw [← sum_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ nn
  exact mul_le_of_le_one_right u.kp.le (u.caps _)

lemma fresh (X : Dep V) (C : Finset V) (hp : Pos p) :
    ∃ z, u.Fit X C p z ∧ u.billZ C p z = u.Pool X C p := by
  choose z hz using fun i => (graph u X i).exists_min hp C
  exact ⟨z,fun i => ⟨C,Subset.rfl,hz i⟩,sum_congr rfl fun i _ =>
    congrArg (u.α i * ·) ((graph u X i).L_eq hp (hz i)).symm⟩

variable {u} {z : Labels V}

lemma Fit.sub (h : u.Fit X C x z) (s : S ⊆ C) : u.Fit X S x z := by
  intro i
  obtain ⟨T,t,h'⟩ := h i
  exact ⟨T,s.trans t,h'⟩

lemma Fit.scale (h : u.Fit X C x z) {c : ℝ} (hc : 0 < c) : u.Fit X C (c • x) z := by
  intro i
  obtain ⟨T,t,h'⟩ := h i
  refine ⟨T,t,h'.1,h'.2.1,fun w hw gw => ?_⟩
  rw [cost_scale,cost_scale]
  exact mul_le_mul_of_nonneg_left (h'.2.2 w hw gw) hc.le

def regret (u : Scale) (X : Dep V) (C : Finset V) (p : V → ℝ) (z : Labels V) (i : ℕ) :=
  u.α i * (cost C p (z i) - (graph u X i).L C p)

lemma Fit.nn (h : u.Fit X C x z) (hp : Pos p) (i : ℕ) : 0 ≤ u.regret X C p z i := by
  obtain ⟨T,t,h'⟩ := h i
  exact mul_nonneg (u.ap i).le (sub_nonneg.mpr
    ((graph u X i).L_le hp h'.1 (fun S s => h'.2.1 _ (s.trans t))))

lemma total_regret (u : Scale) (X : Dep V) (C : Finset V) (p : V → ℝ) (z : Labels V) :
    (∑ i ∈ range (Fintype.card V+1), u.regret X C p z i) = u.billZ C p z - u.Pool X C p := by
  simp only [regret,mul_sub,sum_sub_distrib,billZ,Pool]

lemma Fit.lower (h : u.Fit X C x z) (hp : Pos p) : u.Pool X C p ≤ u.billZ C p z := by
  rw [← sub_nonneg,← total_regret]
  exact sum_nonneg fun i _ => h.nn hp i

lemma Fit.tilt (h : u.Fit X C x z) (hp : Pos p) (hx : Pos x)
    (cl : (graph u X i).Clique B)
    (ne : B.Nonempty) (ab : A ⊆ B) (bc : B ⊆ C) {t c : ℝ} (hc : 0 < c)
    (ht : -(1/2) ≤ t) (small : 1 ≤ 2*c*(1+min 0 t)) :
    u.α i * (t * ((∑ j ∈ A, p j) - (∑ j ∈ A, x j) / (∑ j ∈ B, x j) * (∑ j ∈ B, p j)) -
      c*t^2 * (∑ j ∈ A, p j)) ≤ u.regret X C p z i := by
  obtain ⟨S,s,hs⟩ := h i
  exact mul_le_mul_of_nonneg_left ((graph u X i).tilt cl ne ab bc s hp hx hs hc ht small) (u.ap i).le

omit [DecidableEq V] in
lemma billZ_plus (u : Scale) (C : Finset V) (z : Labels V) (p q : V → ℝ) :
    u.billZ C (p+q) z = u.billZ C p z + u.billZ C q z := by
  simp only [billZ,cost_plus,mul_add,sum_add_distrib]

omit [DecidableEq V] in
lemma billZ_scale (u : Scale) (C : Finset V) (z : Labels V) (p : V → ℝ) (c : ℝ) :
    u.billZ C (c • p) z = c * u.billZ C p z := by
  unfold billZ
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [cost_scale,mul_left_comm]

lemma billZ_cut (u : Scale) (p : V → ℝ) (z : Labels V) (s : S ⊆ C) :
    u.billZ (C \ S) p z + u.billZ S p z = u.billZ C p z := by
  unfold billZ
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_add,cost,cost,cost,sum_sdiff s]

end
end Half.Root.Scale
