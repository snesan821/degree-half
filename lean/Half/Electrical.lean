import Half.Common

/-!
# Lemma 4 with (4), resistance eliminated

The budget is the infimum over pairs `(Q, a)`: `Q` a positive definite correlation matrix without
zeros on `F`, and `a` with `∑ i ∈ W, a i ≥ -log det Q_W` for every vertex set `W`, of
`∑ e ∈ F, c_e (-log q_e²) + ∑ i, p i * a i`. No vertex orders and no compactness. See LEMMA4.md.
Helpers live in `Half.Elec`; the result is `Half.electrical`.
-/

namespace Half
namespace Elec
noncomputable section
open Finset

/-! ## Gram determinants of correlation matrices -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- bilinear form of a square array -/
def bl (Q : V → V → ℝ) (x w : V → ℝ) : ℝ := ∑ j, (∑ k, x k * Q k j) * w j
/-- quadratic form of a square array -/
def qf (Q : V → V → ℝ) (x : V → ℝ) : ℝ := bl Q x x

/-- positive definite correlation matrices -/
structure Corr (Q : V → V → ℝ) : Prop where
  symm : ∀ i j, Q i j = Q j i
  diag : ∀ i, Q i i = 1
  pos : ∀ x : V → ℝ, x ≠ 0 → 0 < qf Q x

/-- `Q` on `W`, the identity elsewhere -/
def cut (Q : V → V → ℝ) (W : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i ∈ W ∧ j ∈ W then Q i j else 0

omit [DecidableEq V] in
theorem bl_symm {Q : V → V → ℝ} (h : ∀ i j, Q i j = Q j i) (x w : V → ℝ) :
    bl Q x w = bl Q w x := by
  unfold bl
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]; ring

omit [DecidableEq V] in
theorem qf_combo {Q : V → V → ℝ} (h : ∀ i j, Q i j = Q j i) (x w : V → ℝ) (t : ℝ) :
    qf Q (fun k => t * x k + w k) = t ^ 2 * qf Q x + 2 * t * bl Q x w + qf Q w := by
  have e : qf Q (fun k => t * x k + w k)
      = t ^ 2 * bl Q x x + t * bl Q x w + t * bl Q w x + bl Q w w := by
    unfold qf bl
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, (t * x k + w k) * Q k j = t * ∑ k, x k * Q k j + ∑ k, w k * Q k j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [e, bl_symm h w x]; unfold qf; ring

omit [DecidableEq V] in
theorem Corr.nonneg {Q : V → V → ℝ} (h : Corr Q) (x : V → ℝ) : 0 ≤ qf Q x := by
  by_cases hx : x = 0
  · subst hx; simp [qf, bl]
  · exact (h.pos x hx).le

theorem cut_mul {Q : V → V → ℝ} (h : Corr Q) {W : Finset V} {x : V → ℝ}
    (hx : ∀ k, k ∉ W → x k = 0) (j : V) :
    ∑ k, x k * cut Q W k j = if j ∈ W then ∑ k, x k * Q k j else 0 := by
  split_ifs with hj
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ W
    · by_cases e : k = j
      · subst e; simp [cut, h.diag]
      · simp [cut, e, hk, hj]
    · simp [hx k hk]
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : k = j
    · subst e; simp [hx k hj]
    · simp [cut, e, hj]

/-- regression of `i` on `W` -/
theorem regress {Q : V → V → ℝ} (h : Corr Q) {W : Finset V} (hd : 0 < (cut Q W).det)
    (i : V) : ∃ b : V → ℝ, (∀ k, k ∉ W → b k = 0) ∧
      ∀ j ∈ W, ∑ k, b k * Q k j = Q i j := by
  have hu : IsUnit (cut Q W).det := hd.ne'.isUnit
  let c : V → ℝ := fun j => if j ∈ W then Q i j else 0
  let b : V → ℝ := Matrix.vecMul c (cut Q W)⁻¹
  have hb : Matrix.vecMul b (cut Q W) = c := by
    simp only [b, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  have hb' : ∀ j, ∑ k, b k * cut Q W k j = c j := fun j => by
    rw [← hb]; rfl
  have h0 : ∀ k, k ∉ W → b k = 0 := by
    intro k hk
    have := hb' k
    rw [Finset.sum_eq_single k] at this
    · simpa [cut, c, hk] using this
    · intro m _ hm; simp [cut, hm, hk]
    · simp
  refine ⟨b, h0, fun j hj => ?_⟩
  have := hb' j
  rw [cut_mul h h0] at this
  simpa [hj, c] using this

/-- one step of the Gram determinant, with the variational meaning of the ratio -/
theorem step {Q : V → V → ℝ} (h : Corr Q) {W : Finset V} (hd : 0 < (cut Q W).det)
    {i : V} (hi : i ∉ W) : ∃ (x : V → ℝ) (l : ℝ), 0 < l ∧ x i = 1 ∧
      (∀ k, k ∉ insert i W → x k = 0) ∧ qf Q x = l ∧
      (∀ y : V → ℝ, (∀ k, k ∉ insert i W → y k = 0) → y i ^ 2 * l ≤ qf Q y) ∧
      (cut Q (insert i W)).det = l * (cut Q W).det := by
  obtain ⟨b, hb0, hb⟩ := regress h hd i
  let x : V → ℝ := fun k => (if k = i then 1 else 0) - b k
  have xi : x i = 1 := by simp [x, hb0 i hi]
  have xs : ∀ k, k ∉ insert i W → x k = 0 := by
    intro k hk
    rw [Finset.mem_insert, not_or] at hk
    simp [x, hk.1, hb0 k hk.2]
  have xW : ∀ j ∈ W, ∑ k, x k * Q k j = 0 := by
    intro j hj
    simp only [x, sub_mul, Finset.sum_sub_distrib, hb j hj]
    simp
  let l : ℝ := ∑ k, x k * Q k i
  have ql : ∀ y : V → ℝ, (∀ k, k ∉ insert i W → y k = 0) → bl Q x y = l * y i := by
    intro y hy
    unfold bl
    rw [Finset.sum_eq_single i]
    · intro j _ hj
      by_cases hjW : j ∈ W
      · rw [xW j hjW, zero_mul]
      · rw [hy j (by simp [hj, hjW]), mul_zero]
    · simp
  have qx : qf Q x = l := by unfold qf; rw [ql x xs, xi, mul_one]
  have lp : 0 < l := by
    rw [← qx]; apply h.pos
    intro e; rw [e] at xi; simp at xi
  refine ⟨x, l, lp, xi, xs, qx, ?_, ?_⟩
  · intro y hy
    let w : V → ℝ := fun k => y k - y i * x k
    have e : y = fun k => y i * x k + w k := by funext k; simp [w]
    have hw : bl Q x w = 0 := by
      rw [ql w fun k hk => by simp [w, hy k hk, xs k hk]]; simp [w, xi]
    have := qf_combo h.symm x w (y i)
    rw [← e, hw, qx] at this
    rw [this]; linarith [h.nonneg w]
  · have e1 : (Matrix.updateRow (cut Q (insert i W)) i
        (∑ k, x k • cut Q (insert i W) k)).det = (cut Q (insert i W)).det := by
      rw [Matrix.det_updateRow_sum, xi, one_smul]
    have e2 : (Matrix.updateRow (cut Q W) i (l • cut Q W i)).det = l * (cut Q W).det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    rw [← e1, ← e2]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun j => if j ∈ W then Q j i / l else 0) i (by simp [hi]) ?_
    intro j k
    have rowi : (∑ m, x m • cut Q (insert i W) m) k = if k = i then l else 0 := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [cut_mul h xs]
      by_cases hk : k = i
      · subst hk; simp [l]
      · by_cases hkW : k ∈ W
        · simp [hk, hkW, xW k hkW]
        · simp [hk, hkW]
    by_cases hj : j = i
    · subst hj
      simp only [Matrix.updateRow_self, rowi, hi, ite_false, zero_mul, add_zero]
      by_cases hk : k = j
      · subst hk; simp [cut]
      · simp [cut, hk, Ne.symm hk, hi]
    · simp only [Matrix.updateRow_ne hj, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = i
      · subst hk
        by_cases hjW : j ∈ W
        · simp [cut, hj, hjW, hi]; field_simp
        · simp [cut, hj, hjW]
      · simp [cut, hk, Ne.symm hk, hj, hi]

/-! ## Rotation by a voltage -/

theorem cut_det_pos {Q : V → V → ℝ} (h : Corr Q) (W : Finset V) : 0 < (cut Q W).det := by
  induction W using Finset.induction_on with
  | empty =>
    have : cut Q ∅ = 1 := by ext i j; simp [cut, Matrix.one_apply]
    rw [this]; simp
  | insert i W hi ih =>
    obtain ⟨x, l, lp, -, -, -, -, hdet⟩ := step h ih hi
    rw [hdet]; exact mul_pos lp ih

/-- layer cost: minus log of the principal determinant -/
def g (Q : V → V → ℝ) (W : Finset V) : ℝ := -Real.log (cut Q W).det

theorem g_empty (Q : V → V → ℝ) : g Q ∅ = 0 := by
  have : cut Q ∅ = 1 := by ext i j; simp [cut, Matrix.one_apply]
  simp [g, this]

theorem g_single (Q : V → V → ℝ) (i : V) : g Q {i} = 0 := by
  have : cut Q {i} = 1 := by
    ext a b
    by_cases e : a = b
    · simp [cut, Matrix.one_apply, e]
    · have : ¬ (a = i ∧ b = i) := fun ⟨p, q⟩ => e (p.trans q.symm)
      simp [cut, e, this]
  simp [g, this]

/-- increments of `g`, with the variational meaning -/
theorem g_step {Q : V → V → ℝ} (h : Corr Q) {W : Finset V} {i : V} (hi : i ∉ W) :
    ∃ (x : V → ℝ) (l : ℝ), 0 < l ∧ x i = 1 ∧
      (∀ k, k ∉ insert i W → x k = 0) ∧ qf Q x = l ∧
      (∀ y : V → ℝ, (∀ k, k ∉ insert i W → y k = 0) → y i ^ 2 * l ≤ qf Q y) ∧
      g Q (insert i W) = g Q W - Real.log l := by
  obtain ⟨x, l, lp, a, b, c, d, hdet⟩ := step h (cut_det_pos h W) hi
  refine ⟨x, l, lp, a, b, c, d, ?_⟩
  unfold g
  rw [hdet, Real.log_mul lp.ne' (cut_det_pos h W).ne']; ring

theorem g_super {Q : V → V → ℝ} (h : Corr Q) {T S : Finset V} (hTS : T ⊆ S) {i : V}
    (hi : i ∉ S) : g Q (insert i T) - g Q T ≤ g Q (insert i S) - g Q S := by
  obtain ⟨x, l, lp, xi, xs, qx, -, e⟩ := g_step h (fun hh => hi (hTS hh) : i ∉ T)
  obtain ⟨x', l', lp', -, -, -, m', e'⟩ := g_step h hi
  have := m' x fun k hk => xs k fun hh => hk (insert_subset_insert i hTS hh)
  rw [xi, qx, one_pow, one_mul] at this
  rw [e, e']
  linarith [Real.log_le_log lp' this]

/-- rotation of the correlations by the voltage `z` -/
def rot (Q : V → V → ℝ) (z : V → ℝ) (t : ℝ) (i j : V) : ℝ :=
  Q i j * Real.cos (t * (z i - z j))

omit [DecidableEq V] in
theorem qf_rot (Q : V → V → ℝ) (z : V → ℝ) (t : ℝ) (x : V → ℝ) :
    qf (rot Q z t) x = qf Q (fun k => x k * Real.cos (t * z k))
      + qf Q (fun k => x k * Real.sin (t * z k)) := by
  unfold qf bl rot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub, Real.cos_sub]; ring

omit [DecidableEq V] in
theorem rot_corr {Q : V → V → ℝ} (h : Corr Q) (z : V → ℝ) (t : ℝ) : Corr (rot Q z t) where
  symm i j := by
    unfold rot
    rw [h.symm i j, ← Real.cos_neg]; congr 2; ring
  diag i := by simp [rot, h.diag]
  pos x hx := by
    rw [qf_rot]
    by_cases hc : (fun k => x k * Real.cos (t * z k)) = 0
    · have hs : (fun k => x k * Real.sin (t * z k)) ≠ 0 := by
        intro hs
        apply hx
        funext k
        have a := congrFun hc k
        have b := congrFun hs k
        have := Real.sin_sq_add_cos_sq (t * z k)
        simp only [Pi.zero_apply] at a b ⊢
        have : x k ^ 2 = 0 := by
          calc x k ^ 2 = (x k * Real.sin (t * z k)) ^ 2 + (x k * Real.cos (t * z k)) ^ 2 := by
                linear_combination -(x k) ^ 2 * this
            _ = 0 := by rw [a, b]; ring
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      linarith [h.pos _ hs, h.nonneg fun k => x k * Real.cos (t * z k)]
    · linarith [h.pos _ hc, h.nonneg fun k => x k * Real.sin (t * z k)]

theorem rot_step {Q : V → V → ℝ} (h : Corr Q) (z : V → ℝ) (t : ℝ) {W : Finset V} {i : V}
    (hi : i ∉ W) :
    g (rot Q z t) (insert i W) - g (rot Q z t) W ≤ g Q (insert i W) - g Q W := by
  obtain ⟨x, l, lp, xi, xs, qx, -, e⟩ := g_step (rot_corr h z t) hi
  obtain ⟨x', l', lp', -, -, -, m', e'⟩ := g_step h hi
  have a := m' (fun k => x k * Real.cos (t * z k)) fun k hk => by simp [xs k hk]
  have b := m' (fun k => x k * Real.sin (t * z k)) fun k hk => by simp [xs k hk]
  have : l' ≤ l := by
    rw [← qx, qf_rot]
    have s := Real.sin_sq_add_cos_sq (t * z i)
    simp only [xi, one_mul] at a b
    calc l' = Real.cos (t * z i) ^ 2 * l' + Real.sin (t * z i) ^ 2 * l' := by
          linear_combination -l' * s
      _ ≤ _ := add_le_add a b
  rw [e, e']
  linarith [Real.log_le_log lp' this]

theorem rot_grow {Q : V → V → ℝ} (h : Corr Q) (z : V → ℝ) (t : ℝ) (T W : Finset V) :
    g (rot Q z t) (W ∪ T) - g Q (W ∪ T) ≤ g (rot Q z t) T - g Q T := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert i W _ ih =>
    rw [insert_union]
    by_cases hi : i ∈ W ∪ T
    · rwa [insert_eq_of_mem hi]
    · linarith [rot_step h z t hi]

theorem qf_pair {Q : V → V → ℝ} (h : Corr Q) (u v : V) (c : ℝ) :
    qf Q (fun k => c * (Pi.single v 1 : V → ℝ) k + (Pi.single u 1 : V → ℝ) k)
      = c ^ 2 + 2 * c * Q u v + 1 := by
  have b : ∀ a b : V, bl Q (Pi.single a 1) (Pi.single b 1) = Q a b := by
    intro a b
    simp [bl, Pi.single_apply]
  rw [qf_combo h.symm]
  unfold qf
  rw [b, b, b, h.diag, h.diag, h.symm v u]; ring

theorem g_pair {Q : V → V → ℝ} (h : Corr Q) {u v : V} (huv : u ≠ v) :
    0 < 1 - Q u v ^ 2 ∧ g Q {u, v} = -Real.log (1 - Q u v ^ 2) := by
  obtain ⟨x, l, lp, xu, xs, qx, m, e⟩ := g_step h (by simpa using huv : u ∉ ({v} : Finset V))
  have a := m (fun k => -Q u v * (Pi.single v 1 : V → ℝ) k + (Pi.single u 1 : V → ℝ) k)
    fun k hk => by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
  rw [qf_pair h] at a
  have hx : x = fun k => x v * (Pi.single v 1 : V → ℝ) k + (Pi.single u 1 : V → ℝ) k := by
    funext k
    by_cases k1 : k = u
    · subst k1; simp [xu, huv]
    · by_cases k2 : k = v
      · subst k2; simp [k1]
      · rw [xs k (by simp [k1, k2])]; simp [k1, k2]
  rw [hx, qf_pair h] at qx
  have hl : l = 1 - Q u v ^ 2 := by
    apply le_antisymm
    · simp [huv] at a; nlinarith
    · nlinarith [sq_nonneg (x v + Q u v)]
  rw [← hl]
  refine ⟨lp, ?_⟩
  rw [e, g_single]; ring

/-- the gain on the pair `u, v` under rotation -/
def gain (q s : ℝ) : ℝ := Real.log (1 - (q * Real.cos s) ^ 2) - Real.log (1 - q ^ 2)

theorem rot_gain {Q : V → V → ℝ} (h : Corr Q) (z : V → ℝ) (t : ℝ) {u v : V} (huv : u ≠ v)
    (W : Finset V) :
    g (rot Q z t) W + (if u ∈ W ∧ v ∈ W then gain (Q u v) (t * (z u - z v)) else 0) ≤ g Q W := by
  split_ifs with hW
  · have := rot_grow h z t {u, v} W
    have hs : W ∪ {u, v} = W := union_eq_left.2 (by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      exacts [hW.1, hW.2])
    rw [hs, (g_pair h huv).2, (g_pair (rot_corr h z t) huv).2] at this
    unfold gain
    unfold rot at this ⊢
    linarith
  · have := rot_grow h z t ∅ W
    simp only [union_empty, g_empty] at this
    linarith

theorem gain_nonneg {Q : V → V → ℝ} (h : Corr Q) {u v : V} (huv : u ≠ v) (s : ℝ) :
    0 ≤ gain (Q u v) s := by
  unfold gain
  rw [sub_nonneg]
  apply Real.log_le_log (g_pair h huv).1
  rw [mul_pow]
  nlinarith [Real.cos_sq_le_one s, sq_nonneg (Q u v)]

/-! ## Greedy points of the layer polyhedron -/

omit [Fintype V] in
/-- greedy vertex of the polyhedron `b(W) ≥ γ(W)`, compared with a point that has room `G`
on every set containing `u` and `v` -/
theorem greedy_aux {γ : Finset V → ℝ} (h0 : γ ∅ = 0)
    (hs : ∀ T S : Finset V, T ⊆ S → ∀ i, i ∉ S → γ (insert i T) - γ T ≤ γ (insert i S) - γ S)
    {a p : V → ℝ} {u v : V} {G : ℝ} (hG : 0 ≤ G)
    (ha : ∀ W, γ W + (if u ∈ W ∧ v ∈ W then G else 0) ≤ ∑ i ∈ W, a i) (S : Finset V) :
    ∃ b : V → ℝ, (∀ W, W ⊆ S → γ W ≤ ∑ i ∈ W, b i) ∧ ∑ i ∈ S, b i = γ S ∧
      ∀ m : ℝ, (∀ i ∈ S, m ≤ p i) →
        m * (∑ i ∈ S, a i - γ S) + (if u ∈ S ∧ v ∈ S then (min (p u) (p v) - m) * G else 0)
          ≤ ∑ i ∈ S, p i * (a i - b i) := by
  induction S using Finset.induction_on_min_value p with
  | empty => exact ⟨0, by simp [Finset.subset_empty, h0], by simp [h0], by simp [h0]⟩
  | insert i S hi hmin ih =>
    obtain ⟨b, b1, b2, b3⟩ := ih
    let b' : V → ℝ := fun k => if k = i then γ (insert i S) - γ S else b k
    have bi : b' i = γ (insert i S) - γ S := by simp [b']
    have bs : ∀ W : Finset V, i ∉ W → ∀ k ∈ W, b' k = b k := by
      intro W hW k hk
      have : k ≠ i := fun e => hW (e ▸ hk)
      simp [b', this]
    refine ⟨b', ?_, ?_, ?_⟩
    · intro W hW
      by_cases hiW : i ∈ W
      · have h1 : W.erase i ⊆ S := by
          intro k hk
          rw [mem_erase] at hk
          exact (mem_insert.1 (hW hk.2)).resolve_left hk.1
        have h2 := hs _ _ h1 i hi
        rw [insert_erase hiW] at h2
        rw [← add_sum_erase W b' hiW, bi, sum_congr rfl (bs _ (notMem_erase i W))]
        linarith [b1 _ h1]
      · rw [sum_congr rfl (bs W hiW)]
        exact b1 W fun k hk => (mem_insert.1 (hW hk)).resolve_left fun e => hiW (e ▸ hk)
    · rw [sum_insert hi, bi, sum_congr rfl (bs S hi), b2]; ring
    · intro m hm
      have hmi := hm i (mem_insert_self i S)
      have h3 := b3 (p i) hmin
      have hD := ha (insert i S)
      rw [sum_insert hi] at hD
      have hbs : ∑ k ∈ S, p k * (a k - b' k) = ∑ k ∈ S, p k * (a k - b k) :=
        sum_congr rfl fun k hk => by rw [bs S hi k hk]
      rw [sum_insert hi, sum_insert hi, bi, hbs]
      set D := a i + ∑ k ∈ S, a k - γ (insert i S) with hDdef
      have key : m * D + (if u ∈ insert i S ∧ v ∈ insert i S then (min (p u) (p v) - m) * G else 0)
          ≤ p i * D + (if u ∈ S ∧ v ∈ S then (min (p u) (p v) - p i) * G else 0) := by
        by_cases hB : u ∈ insert i S ∧ v ∈ insert i S
        · rw [ite_eq_left hB] at hD ⊢
          have hDG : G ≤ D := by rw [hDdef]; linarith
          have := mul_le_mul_of_nonneg_left hDG (sub_nonneg.2 hmi)
          by_cases hA : u ∈ S ∧ v ∈ S
          · rw [ite_eq_left hA]; nlinarith
          · rw [ite_eq_right hA]
            have hc : min (p u) (p v) ≤ p i := by
              simp only [mem_insert] at hB
              rcases hB with ⟨rfl | hu, rfl | hv⟩
              · exact min_le_left _ _
              · exact min_le_left _ _
              · exact min_le_right _ _
              · exact absurd ⟨hu, hv⟩ hA
            have := mul_le_mul_of_nonneg_right hc hG
            nlinarith
        · have hA : ¬ (u ∈ S ∧ v ∈ S) := fun hA =>
            hB ⟨mem_insert_of_mem hA.1, mem_insert_of_mem hA.2⟩
          rw [ite_eq_right hB] at hD ⊢
          rw [ite_eq_right hA]
          have hD0 : 0 ≤ D := by rw [hDdef]; linarith
          linarith [mul_le_mul_of_nonneg_right hmi hD0]
      have e : p i * D = p i * (a i - (γ (insert i S) - γ S)) + p i * (∑ k ∈ S, a k - γ S) := by
        rw [hDdef]; ring
      linarith

theorem greedy {γ : Finset V → ℝ} (h0 : γ ∅ = 0)
    (hs : ∀ T S : Finset V, T ⊆ S → ∀ i, i ∉ S → γ (insert i T) - γ T ≤ γ (insert i S) - γ S)
    {a p : V → ℝ} (hp : ∀ i, 0 < p i) {u v : V} {G : ℝ} (hG : 0 ≤ G)
    (ha : ∀ W, γ W + (if u ∈ W ∧ v ∈ W then G else 0) ≤ ∑ i ∈ W, a i) :
    ∃ b : V → ℝ, (∀ W, γ W ≤ ∑ i ∈ W, b i) ∧
      ∑ i, p i * b i + min (p u) (p v) * G ≤ ∑ i, p i * a i := by
  obtain ⟨b, b1, -, b3⟩ := greedy_aux (p := p) h0 hs hG ha univ
  refine ⟨b, fun W => b1 W (subset_univ W), ?_⟩
  have := b3 0 fun i _ => (hp i).le
  simp only [mem_univ, and_self, ite_true, zero_mul, zero_add, sub_zero, mul_sub,
    sum_sub_distrib] at this
  linarith

/-! ## The limit of small rotations -/

section
open Filter Topology
theorem sin_sq_ge {x : ℝ} (hx : x ^ 2 ≤ 1) : x ^ 2 * (1 - x ^ 2) ≤ Real.sin x ^ 2 := by
  have pos : ∀ y : ℝ, 0 < y → y ^ 2 ≤ 1 → y ^ 2 * (1 - y ^ 2) ≤ Real.sin y ^ 2 := by
    intro y hy h
    have h1 := (Real.sin_gt_sub_cube hy).le
    have h2 : 0 ≤ y - y ^ 3 / 6 := by nlinarith
    calc y ^ 2 * (1 - y ^ 2) ≤ (y - y ^ 3 / 6) ^ 2 := by
          nlinarith [sq_nonneg (y ^ 3), sq_nonneg (y ^ 2)]
      _ ≤ _ := pow_le_pow_left₀ h2 h1 2
  rcases lt_trichotomy x 0 with h | h | h
  · have := pos (-x) (by linarith) (by simpa using hx)
    simpa using this
  · subst h; simp
  · exact pos x h hx

theorem cos_pos_of {s : ℝ} (hs : s ^ 2 < 1) : 0 < Real.cos s := by
  have := Real.one_sub_sq_div_two_le_cos (x := s); linarith

theorem neg_log_cos {s : ℝ} (hs : s ^ 2 < 1) :
    -Real.log (Real.cos s ^ 2) ≤ s ^ 2 / (1 - s ^ 2) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 : 1 - s ^ 2 ≤ Real.cos s ^ 2 := by nlinarith [sq_nonneg (s ^ 2)]
  have h3 : 0 < 1 - s ^ 2 := by linarith
  have h4 := Real.log_le_log h3 h2
  have h5 := Real.one_sub_inv_le_log_of_pos h3
  have h6 : s ^ 2 / (1 - s ^ 2) = (1 - s ^ 2)⁻¹ - 1 := by field_simp; ring
  rw [h6]; linarith

/-- one rotation: the gain bounds the correlation of the pair -/
theorem corr_bound {q t Y h : ℝ} (hq : q ≠ 0) (hq1 : 0 < 1 - q ^ 2) (ht : 0 < t) (hh : 0 < h)
    (hX : t ^ 2 * h < 1) (htY : (t * Y) ^ 2 ≤ 1) (hg : gain q (t * Y) ≤ t ^ 2 * h) :
    Real.log (1 + (1 - t ^ 2 * h) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) / h) ≤ -Real.log (q ^ 2) := by
  have hq2 : 0 < q ^ 2 := by positivity
  have hs := sin_sq_ge htY
  have hsc := Real.sin_sq_add_cos_sq (t * Y)
  set s := Real.sin (t * Y) ^ 2
  have hA : 1 - (q * Real.cos (t * Y)) ^ 2 = (1 - q ^ 2) + q ^ 2 * s := by
    rw [mul_pow]; linear_combination -q ^ 2 * hsc
  have hs0 : 0 ≤ s := sq_nonneg _
  have hA0 : 0 < (1 - q ^ 2) + q ^ 2 * s := by positivity
  have h1 : q ^ 2 * s ≤ t ^ 2 * h * ((1 - q ^ 2) + q ^ 2 * s) := by
    unfold gain at hg
    rw [hA, ← Real.log_div hA0.ne' hq1.ne'] at hg
    have := (Real.one_sub_inv_le_log_of_pos (div_pos hA0 hq1)).trans hg
    rw [inv_div, one_sub_div hA0.ne', div_le_iff₀ hA0] at this
    linarith
  have hX' : 0 < 1 - t ^ 2 * h := by linarith
  have h2 : (1 - t ^ 2 * h) * (t ^ 2 * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2))) * q ^ 2
      ≤ t ^ 2 * (h * (1 - q ^ 2)) := by
    have : t ^ 2 * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) ≤ s := by
      refine le_trans (le_of_eq ?_) hs; ring
    have := mul_le_mul_of_nonneg_left this (mul_pos hX' hq2).le
    linarith
  have h3 : (1 - t ^ 2 * h) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) * q ^ 2 ≤ h * (1 - q ^ 2) :=
    le_of_mul_le_mul_left (by linarith) (pow_pos ht 2)
  have h4 : (1 - t ^ 2 * h) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) / h ≤ (q ^ 2)⁻¹ - 1 := by
    rw [div_le_iff₀ hh]
    have : ((q ^ 2)⁻¹ - 1) * h = h * (1 - q ^ 2) / q ^ 2 := by field_simp
    rw [this, le_div_iff₀ hq2]; exact h3
  have h5 : 0 ≤ (1 - t ^ 2 * h) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) / h := by
    have : 0 ≤ 1 - t ^ 2 * Y ^ 2 := by linarith [mul_pow t Y 2]
    positivity
  rw [← Real.log_inv]
  exact Real.log_le_log (by linarith) (by linarith)

/-- the limit of small rotations -/
theorem drop_limit {c E Y D m : ℝ} (hc : 0 < c) (hE : 0 < E) (hYE : c * Y ^ 2 ≤ E)
    (hYm : |Y| ≤ m)
    (H : ∀ t : ℝ, 0 < t → (t * m) ^ 2 < 1 → ∃ q : ℝ, q ≠ 0 ∧ 0 < 1 - q ^ 2 ∧
      c * -Real.log (q ^ 2) ≤ D + t ^ 4 ∧
      c * gain q (t * Y) ≤ t ^ 4 + t ^ 2 * E / (1 - (t * m) ^ 2)) :
    c ^ 2 * Y ^ 2 ≤ 2 * D * E := by
  let h : ℝ → ℝ := fun t => (t ^ 2 + E / (1 - (t * m) ^ 2)) / c
  let f : ℝ → ℝ := fun t =>
    c * Real.log (1 + (1 - t ^ 2 * h t) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) / h t) - t ^ 4
  have h0 : h 0 = E / c := by simp [h]
  have hcont : ContinuousAt h 0 := by
    have : (1 - ((0 : ℝ) * m) ^ 2) ≠ 0 := by simp
    fun_prop (disch := assumption)
  have h0pos : 0 < h 0 := by rw [h0]; positivity
  have hx0 : 0 ≤ c * Y ^ 2 / E := by positivity
  have f0 : f 0 = c * Real.log (1 + c * Y ^ 2 / E) := by
    have e : 1 + (1 - (0 : ℝ) ^ 2 * h 0) * (Y ^ 2 * (1 - (0 : ℝ) ^ 2 * Y ^ 2)) / h 0
        = 1 + c * Y ^ 2 / E := by
      rw [h0]; field_simp; ring
    simp only [f]
    rw [e]; ring
  have fcont : ContinuousAt f 0 := by
    have a : h 0 ≠ 0 := h0pos.ne'
    have b : 1 + (1 - (0 : ℝ) ^ 2 * h 0) * (Y ^ 2 * (1 - (0 : ℝ) ^ 2 * Y ^ 2)) / h 0 ≠ 0 := by
      have : 0 ≤ Y ^ 2 / h 0 := by positivity
      simp; linarith
    have hin : ContinuousAt
        (fun t : ℝ => 1 + (1 - t ^ 2 * h t) * (Y ^ 2 * (1 - t ^ 2 * Y ^ 2)) / h t) 0 := by
      fun_prop (disch := assumption)
    exact (continuousAt_const.mul (hin.log b)).sub (by fun_prop)
  have ev1 : ∀ᶠ t in 𝓝 (0 : ℝ), (t * m) ^ 2 < 1 := by
    have : ContinuousAt (fun t : ℝ => (t * m) ^ 2) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  have ev2 : ∀ᶠ t in 𝓝 (0 : ℝ), t ^ 2 * h t < 1 := by
    have : ContinuousAt (fun t : ℝ => t ^ 2 * h t) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  have fD : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ D := by
    filter_upwards [nhdsWithin_le_nhds ev1, nhdsWithin_le_nhds ev2, self_mem_nhdsWithin]
      with t h1 h2 (ht : 0 < t)
    obtain ⟨q, hq, hq1, a, b⟩ := H t ht h1
    have hhp : 0 < h t := by
      have : 0 < 1 - (t * m) ^ 2 := by linarith
      simp only [h]; positivity
    have b' : gain q (t * Y) ≤ t ^ 2 * h t := by
      have : t ^ 2 * h t = (t ^ 4 + t ^ 2 * E / (1 - (t * m) ^ 2)) / c := by
        simp only [h]; ring
      rw [this, le_div_iff₀ hc]; linarith
    have hY1 : (t * Y) ^ 2 ≤ 1 := by
      have : Y ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hYm 2
      have := mul_le_mul_of_nonneg_left this (sq_nonneg t)
      rw [mul_pow] at h1 ⊢; linarith
    have := mul_le_mul_of_nonneg_left (corr_bound hq hq1 ht hhp h2 hY1 b') hc.le
    simp only [f]; linarith
  have lim : f 0 ≤ D := le_of_tendsto (fcont.tendsto.mono_left nhdsWithin_le_nhds) fD
  rw [f0] at lim
  have hx1 : c * Y ^ 2 / E ≤ 1 := by rw [div_le_one hE]; exact hYE
  have hl : c * Y ^ 2 / E / 2 ≤ Real.log (1 + c * Y ^ 2 / E) := by
    have hp : 0 < 1 + c * Y ^ 2 / E := by linarith
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    generalize c * Y ^ 2 / E = x at *
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this]
    exact div_le_div_of_nonneg_left hx0 hp (by linarith)
  have := (mul_le_mul_of_nonneg_left hl hc.le).trans lim
  have e : c * (c * Y ^ 2 / E / 2) = c ^ 2 * Y ^ 2 / (2 * E) := by field_simp
  rw [e, div_le_iff₀ (by positivity)] at this
  linarith

end

/-! ## The budget -/

/-- `-log q²` on an edge -/
def nl (Q : V → V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j => -Real.log (Q i j * Q j i),
    fun _ _ => congrArg (fun r => -Real.log r) (mul_comm _ _)⟩ e

/-- a correlation matrix without zeros on `F` and a point above its layer costs -/
structure Adm (F : Finset (Sym2 V)) (x : (V → V → ℝ) × (V → ℝ)) : Prop where
  corr : Corr x.1
  edge : ∀ i j, s(i, j) ∈ F → x.1 i j ≠ 0
  feas : ∀ W, g x.1 W ≤ ∑ i ∈ W, x.2 i

def cost (F : Finset (Sym2 V)) (p : V → ℝ) (x : (V → V → ℝ) × (V → ℝ)) : ℝ :=
  ∑ e ∈ F, ce p e * nl x.1 e + ∑ i, p i * x.2 i

/-- the electrical budget -/
def elB (F : Finset (Sym2 V)) (p : V → ℝ) : ℝ := ⨅ x : {x // Adm F x}, cost F p x.1

theorem nl_nonneg {Q : V → V → ℝ} (h : Corr Q) (e : Sym2 V) : 0 ≤ nl Q e := by
  induction e using Sym2.ind with
  | _ i j =>
    change 0 ≤ -Real.log (Q i j * Q j i)
    rw [h.symm j i]
    by_cases hij : i = j
    · subst hij; simp [h.diag]
    · have := (g_pair h hij).1
      rw [neg_nonneg]
      exact Real.log_nonpos (mul_self_nonneg _) (by nlinarith)

omit [Fintype V] [DecidableEq V] in
theorem ce_pos {p : V → ℝ} (hp : ∀ v, 0 < p v) (e : Sym2 V) : 0 < ce p e := by
  induction e using Sym2.ind with
  | _ i j => exact lt_min (hp i) (hp j)

theorem cost_nonneg {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v)
    {x : (V → V → ℝ) × (V → ℝ)} (hx : Adm F x) : 0 ≤ cost F p x := by
  refine add_nonneg (sum_nonneg fun e _ => mul_nonneg (ce_pos hp e).le (nl_nonneg hx.corr e))
    (sum_nonneg fun i _ => mul_nonneg (hp i).le ?_)
  have := hx.feas {i}
  rwa [g_single, sum_singleton] at this

theorem elB_le {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v)
    {x : (V → V → ℝ) × (V → ℝ)} (hx : Adm F x) : elB F p ≤ cost F p x :=
  ciInf_le (f := fun x : {x // Adm F x} => cost F p x.1)
    ⟨0, by rintro _ ⟨y, rfl⟩; exact cost_nonneg hp y.2⟩ ⟨x, hx⟩

/-! ### the star -/

def star (d : ℕ) (i j : V) : ℝ := if i = j then 1 else (d : ℝ) / (d + 1)

theorem qf_star (d : ℕ) (x : V → ℝ) :
    qf (star d) x = (d * (∑ i, x i) ^ 2 + ∑ i, x i ^ 2) / (d + 1) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have e : ∀ j, ∑ k, x k * star d k j = (d * ∑ k, x k + x j) / (d + 1) := by
    intro j
    have : ∀ k, x k * star d k j
        = d / (d + 1) * x k + (if k = j then x k / (d + 1) else 0) := by
      intro k; unfold star
      split_ifs <;> field_simp
      ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]
    ring
  unfold qf bl
  simp only [e]
  have : ∀ j, (d * ∑ k, x k + x j) / (d + 1) * x j
      = d * (∑ k, x k) / (d + 1) * x j + x j ^ 2 / (d + 1) := by intro j; ring
  simp only [this, sum_add_distrib, ← mul_sum, ← sum_div]
  ring

theorem star_corr (d : ℕ) : Corr (star d : V → V → ℝ) where
  symm i j := by simp [star, eq_comm]
  diag i := by simp [star]
  pos x hx := by
    rw [qf_star]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < x i ^ 2 := by have : x i ≠ 0 := hi; positivity
    have h2 := single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    have h3 : 0 < ∑ i, x i ^ 2 := lt_of_lt_of_le h1 h2
    positivity

theorem star_adm {d : ℕ} (hd : 1 ≤ d) (F : Finset (Sym2 V)) :
    Adm F (star d, fun _ : V => Real.log (d + 1)) where
  corr := star_corr d
  edge i j _ := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [star]; split_ifs <;> positivity
  feas W := by
    induction W using Finset.induction_on with
    | empty => simp [g_empty]
    | insert i W hi ih =>
      obtain ⟨x, l, lp, xi, -, qx, -, e⟩ := g_step (star_corr d) hi
      have hd : (0 : ℝ) < d + 1 := by positivity
      have h2 := single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have hl : ((d : ℝ) + 1)⁻¹ ≤ l := by
        rw [← qx, qf_star, inv_eq_one_div]
        apply div_le_div_of_nonneg_right _ hd.le
        simp only [xi, one_pow] at h2
        have : 0 ≤ (d : ℝ) * (∑ i, x i) ^ 2 := by positivity
        linarith
      have := Real.log_le_log (by positivity) hl
      rw [Real.log_inv] at this
      rw [sum_insert hi, e]; linarith

instance (F : Finset (Sym2 V)) : Nonempty {x // Adm F x} := ⟨⟨_, star_adm le_rfl F⟩⟩

theorem ce_sum {d : ℕ} {F : Finset (Sym2 V)} (hF : Board d F) {p : V → ℝ} (hp : ∀ v, 0 < p v) :
    2 * ∑ e ∈ F, ce p e ≤ d * ∑ v, p v := by
  have h1 : ∀ e ∈ F, 2 * ce p e ≤ ∑ v, if v ∈ e then p v else 0 := by
    intro e he
    have hn := hF.1 e he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa using hn
      have : ∑ v, (if v ∈ s(i, j) then p v else 0) = p i + p j := by
        rw [← sum_filter, ← sum_pair hij]
        refine sum_congr ?_ fun _ _ => rfl
        ext v; simp
      rw [this]
      change 2 * min (p i) (p j) ≤ _
      linarith [min_le_left (p i) (p j), min_le_right (p i) (p j)]
  rw [mul_sum]
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF.2 v) (hp v).le

theorem elB_upper {d : ℕ} (hd : 1 ≤ d) {F : Finset (Sym2 V)} (hF : Board d F) {p : V → ℝ}
    (hp : ∀ v, 0 < p v) : elB F p ≤ (1 + Real.log (d + 1)) * ∑ v, p v := by
  refine (elB_le hp (star_adm hd F)).trans ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ e ∈ F, ce p e * nl (star d) e ≤ ce p e * (2 / d) := by
    intro e he
    refine mul_le_mul_of_nonneg_left ?_ (ce_pos hp e).le
    have hn := hF.1 e he
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa using hn
      change -Real.log (star d i j * star d j i) ≤ _
      simp only [star, hij, hij.symm, ite_false]
      have h0 : (0 : ℝ) < d / (d + 1) := by positivity
      have := Real.one_sub_inv_le_log_of_pos h0
      have e : (1 : ℝ) - (d / (d + 1) : ℝ)⁻¹ = -(1 / d) := by field_simp; ring
      rw [e] at this
      rw [Real.log_mul h0.ne' h0.ne']
      have e2 : (2 : ℝ) / d = 2 * (1 / d) := by ring
      linarith
  have h2 := sum_le_sum h1
  rw [← sum_mul] at h2
  have h3 : (∑ e ∈ F, ce p e) * (2 / d) ≤ ∑ v, p v := by
    have := ce_sum hF hp
    rw [mul_div_assoc', div_le_iff₀ hd0]; linarith
  unfold cost
  simp only [← sum_mul]
  linarith

/-! ### price dependence -/

theorem elB_smul (F : Finset (Sym2 V)) (p : V → ℝ) {c : ℝ} (hc : 0 < c) :
    elB F (fun v => c * p v) = c * elB F p := by
  unfold elB
  rw [Real.mul_iInf_of_nonneg hc.le]
  congr 1; funext x
  unfold cost
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [← mul_assoc]; congr 1
    induction e using Sym2.ind with
    | _ i j => exact (mul_min_of_nonneg _ _ hc.le).symm
  · exact sum_congr rfl fun i _ => mul_assoc _ _ _

theorem elB_add (F : Finset (Sym2 V)) {p q : V → ℝ} (hp : ∀ v, 0 < p v) (hq : ∀ v, 0 < q v) :
    elB F p + elB F q ≤ elB F (fun v => p v + q v) := by
  refine le_ciInf fun x => ?_
  refine (add_le_add (elB_le hp x.2) (elB_le hq x.2)).trans ?_
  unfold cost
  have h1 : ∑ e ∈ F, ce p e * nl x.1.1 e + ∑ e ∈ F, ce q e * nl x.1.1 e
      ≤ ∑ e ∈ F, ce (fun v => p v + q v) e * nl x.1.1 e := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nl_nonneg x.2.corr e)
    induction e using Sym2.ind with
    | _ i j => exact min_add_min_le_min_add_add
  have h2 : ∑ i, (p i + q i) * x.1.2 i = ∑ i, p i * x.1.2 i + ∑ i, q i * x.1.2 i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => add_mul _ _ _
  rw [h2]; linarith

/-! ### deletion -/

theorem adm_erase {F : Finset (Sym2 V)} {x : (V → V → ℝ) × (V → ℝ)} (hx : Adm F x)
    (e : Sym2 V) : Adm (F.erase e) x :=
  ⟨hx.corr, fun i j h => hx.edge i j (mem_of_mem_erase h), hx.feas⟩

theorem cost_erase {F : Finset (Sym2 V)} {p : V → ℝ} {x : (V → V → ℝ) × (V → ℝ)} {e : Sym2 V}
    (he : e ∈ F) : cost (F.erase e) p x + ce p e * nl x.1 e = cost F p x := by
  unfold cost
  rw [← add_sum_erase F _ he]; ring

theorem elB_erase {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v) {e : Sym2 V}
    (he : e ∈ F) : elB (F.erase e) p ≤ elB F p := by
  refine le_ciInf fun x => (elB_le hp (adm_erase x.2 e)).trans ?_
  rw [← cost_erase he]
  linarith [mul_nonneg (ce_pos hp e).le (nl_nonneg x.2.corr e)]

/-- cost of rotating an admissible point -/
theorem rotate_cost {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v)
    {x : (V → V → ℝ) × (V → ℝ)} (hx : Adm F x) {u v : V} (huv : u ≠ v) (y : V → ℝ)
    {m t : ℝ} (hy : ∀ i j, |y i - y j| ≤ m) (ht : (t * m) ^ 2 < 1) :
    elB F p + min (p u) (p v) * gain (x.1 u v) (t * (y u - y v))
      ≤ cost F p x + t ^ 2 * energy F p y / (1 - (t * m) ^ 2) := by
  have hs : ∀ i j, (t * (y i - y j)) ^ 2 ≤ (t * m) ^ 2 := by
    intro i j
    rw [mul_pow, mul_pow, ← sq_abs (y i - y j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hy i j) 2) (sq_nonneg t)
  have hR := rot_corr hx.corr y t
  obtain ⟨b, b1, b2⟩ := greedy (g_empty (rot x.1 y t))
    (fun T S h i hi => g_super hR h hi) hp (gain_nonneg hx.corr huv (t * (y u - y v)))
    (fun W => (rot_gain hx.corr y t huv W).trans (hx.feas W))
  have hA : Adm F (rot x.1 y t, b) := by
    refine ⟨hR, fun i j h => mul_ne_zero (hx.edge i j h) ?_, b1⟩
    exact (cos_pos_of ((hs i j).trans_lt ht)).ne'
  have h1 : ∀ e ∈ F, ce p e * nl (rot x.1 y t) e
      ≤ ce p e * nl x.1 e + t ^ 2 / (1 - (t * m) ^ 2) * (ce p e * sq y e) := by
    intro e he
    have : nl (rot x.1 y t) e ≤ nl x.1 e + t ^ 2 / (1 - (t * m) ^ 2) * sq y e := by
      induction e using Sym2.ind with
      | _ i j =>
        change -Real.log (rot x.1 y t i j * rot x.1 y t j i)
          ≤ -Real.log (x.1 i j * x.1 j i) + t ^ 2 / (1 - (t * m) ^ 2) * (y i - y j) ^ 2
        have hq := hx.edge i j he
        have hlt := (hs i j).trans_lt ht
        have hc := cos_pos_of hlt
        rw [hR.symm j i, hx.corr.symm j i]
        unfold rot
        have e1 : x.1 i j * Real.cos (t * (y i - y j)) * (x.1 i j * Real.cos (t * (y i - y j)))
            = x.1 i j * x.1 i j * Real.cos (t * (y i - y j)) ^ 2 := by ring
        rw [e1, Real.log_mul (mul_ne_zero hq hq) (pow_pos hc 2).ne']
        have h2 := neg_log_cos hlt
        have h3 : (t * (y i - y j)) ^ 2 / (1 - (t * (y i - y j)) ^ 2)
            ≤ (t * (y i - y j)) ^ 2 / (1 - (t * m) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [hs i j])
        have h4 : (t * (y i - y j)) ^ 2 / (1 - (t * m) ^ 2)
            = t ^ 2 / (1 - (t * m) ^ 2) * (y i - y j) ^ 2 := by ring
        linarith
    have := mul_le_mul_of_nonneg_left this (ce_pos hp e).le
    linarith
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, ← mul_sum] at h2
  have h3 := elB_le hp hA
  have h4 : t ^ 2 * energy F p y / (1 - (t * m) ^ 2)
      = t ^ 2 / (1 - (t * m) ^ 2) * ∑ e ∈ F, ce p e * sq y e := by unfold energy; ring
  rw [h4]
  unfold cost at h3 ⊢
  linarith

omit [Fintype V] [DecidableEq V] in
theorem edge_le_energy {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v) {u v : V}
    (he : s(u, v) ∈ F) (y : V → ℝ) : min (p u) (p v) * (y u - y v) ^ 2 ≤ energy F p y := by
  refine single_le_sum (f := fun e => ce p e * sq y e) (fun e _ => ?_) he
  refine mul_nonneg (ce_pos hp e).le ?_
  induction e using Sym2.ind with
  | _ i j => exact sq_nonneg (y i - y j)

theorem elB_drop {F : Finset (Sym2 V)} {p : V → ℝ} (hp : ∀ v, 0 < p v) {u v : V}
    (huv : u ≠ v) (he : s(u, v) ∈ F) (y : V → ℝ) :
    min (p u) (p v) ^ 2 * (y u - y v) ^ 2
      ≤ 2 * (elB F p - elB (F.erase s(u, v)) p) * energy F p y := by
  have hc : 0 < min (p u) (p v) := lt_min (hp u) (hp v)
  have hE := edge_le_energy hp he y
  have hD := elB_erase hp he
  by_cases hY : y u - y v = 0
  · rw [hY] at hE ⊢
    have : 0 ≤ energy F p y := by linarith
    have := mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hD)) this
    linarith
  have hEp : 0 < energy F p y := lt_of_lt_of_le (by positivity) hE
  let m : ℝ := 2 * ∑ i, |y i|
  have hy : ∀ i j, |y i - y j| ≤ m := by
    intro i j
    have h := fun i => single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (mem_univ i)
    have := abs_sub (y i) (y j)
    simp only [m]; linarith [h i, h j]
  refine drop_limit hc hEp hE (hy u v) fun t ht htm => ?_
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt
    (show elB F p < elB F p + t ^ 4 from lt_add_of_pos_right _ (by positivity))
  refine ⟨x.1.1 u v, x.2.edge u v he, (g_pair x.2.corr huv).1, ?_, ?_⟩
  · have h1 := elB_le hp (adm_erase x.2 s(u, v))
    have h2 := cost_erase (p := p) (x := x.1) he
    have h3 : ce p s(u, v) * nl x.1.1 s(u, v)
        = min (p u) (p v) * -Real.log (x.1.1 u v ^ 2) := by
      change min (p u) (p v) * -Real.log (x.1.1 u v * x.1.1 v u) = _
      rw [x.2.corr.symm v u, pow_two]
    rw [h3] at h2
    linarith
  · have := rotate_cost hp x.2 huv y hy htm
    linarith

end
end Elec

open Finset Elec in
theorem electrical {V : Type} [Fintype V] [DecidableEq V] (d : ℕ) (hd : 1 ≤ d) :
    ∃ B : Finset (Sym2 V) → (V → ℝ) → ℝ,
    ∀ F, Board d F → ∀ p : V → ℝ, (∀ v, 0 < p v) →
      0 ≤ B F p ∧
      B F p ≤ (1 + Real.log (d + 1)) * ∑ v, p v ∧
      (∀ c > 0, B F (fun v => c * p v) = c * B F p) ∧
      (∀ q : V → ℝ, (∀ v, 0 < q v) → B F p + B F q ≤ B F (fun v => p v + q v)) ∧
      ∀ u v : V, s(u, v) ∈ F →
        B (F.erase s(u, v)) p ≤ B F p ∧
        ∀ y : V → ℝ, (min (p u) (p v)) ^ 2 * (y u - y v) ^ 2
          ≤ 2 * (B F p - B (F.erase s(u, v)) p) * energy F p y := by
  refine ⟨elB, fun F hF p hp => ⟨le_ciInf fun x => cost_nonneg hp x.2, elB_upper hd hF hp,
    fun c hc => elB_smul F p hc, fun q hq => elB_add F hp hq, fun u v he =>
      ⟨elB_erase hp he, fun y => elB_drop hp ?_ he y⟩⟩⟩
  simpa using hF.1 _ he

end Half

