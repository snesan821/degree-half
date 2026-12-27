import Half.Play

/-! Theorem 2 (a) of the paper with the precise bound. -/

namespace Half.Root
open Finset Real
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  {r d : ℕ} {H : E → Finset V} {Y : Finset E}

def shadow (H : E → Finset V) (Y : Finset E) : Dep V where
  N v := insert v ((Y.filter fun e => v ∈ H e).biUnion fun e => (H e).erase v)
  self v := mem_insert_self ..
  rev i j h := by
    simp only [mem_insert,mem_biUnion,mem_filter,mem_erase] at h ⊢
    grind

omit [Fintype V] [DecidableEq E] in
lemma local_shadow (H : E → Finset V) (Y : Finset E) : Local (shadow H Y) H Y := by
  intro e he i hi j hj
  simp only [shadow,mem_insert,mem_biUnion,mem_filter,mem_erase]
  by_cases l : j = i
  · exact Or.inl l
  exact Or.inr ⟨e,⟨he,hi⟩,l,hj⟩

omit [Fintype V] [DecidableEq E] in
lemma shadow_size (rank : ∀ e ∈ Y, (H e).card ≤ r)
    (deg : ∀ v, degree H Y v ≤ d) (v : V) : ((shadow H Y).N v).card ≤ (r-1)*d+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum (g:=fun _ => r-1) (fun e he => ?_))
  · rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (deg v)
  rw [card_erase_of_mem (mem_filter.mp he).2]
  exact Nat.sub_le_sub_right (rank _ (mem_filter.mp he).1) 1

def width (d D : ℕ) : ℝ :=
  min (d:ℝ) (441/20 * √((d:ℝ)*log D) + 1141/4*log D)

lemma budget {L x : ℝ} (big : 6 ≤ L) (large : 31 ≤ x) :
    12*(15*L/(16/(x+12))) + 2 + 27/40*(16/(x+12))*(x^2*L) ≤
      (1-27/40*(16/(x+12)))*(441/20*(x*L) + 1141/4*L) := by
  have : 0 < x+12 := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_right large (by linarith : 0 ≤ L),
    mul_le_mul_of_nonneg_left big (by linarith : 0 ≤ x),big]

lemma parameters {D : ℕ} (hd : 2 ≤ d) (dd : d+1 ≤ D)
    (h : 441/20 * √((d:ℝ)*log D) + 1141/4*log D < d) :
    ∃ u : Scale, u.D = D ∧ u.simple = false ∧
      12*u.K + 2 + 27/40*u.η*d ≤ (1-27/40*u.η)*(441/20*√((d:ℝ)*log D)+1141/4*log D) := by
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have three : (3:ℝ) ≤ D := by exact_mod_cast (show 3 ≤ D by omega)
  have posD : (0:ℝ) < D := by linarith
  have lp : 1 ≤ log D := by
    rw [le_log_iff_exp_le posD]
    linarith [exp_one_lt_d9]
  have l : 0 < log D := by linarith
  let k := √((d:ℝ)*log D)
  let x := k / log D
  have xp : 0 < x := by unfold x k; positivity
  have val : x*log D = k := div_mul_cancel₀ _ l.ne'
  have square : x^2 * log D = d := by
    unfold x k
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
  change 441/20*k + _ < _ at h
  have large : 31 ≤ x := by
    by_contra! bad
    have k' := mul_neg_of_neg_of_pos (sub_neg.mpr bad) (show 0 < x + 179/20 by linarith)
    linarith only [mul_neg_of_neg_of_pos k' l,h,val,square,l]
  have huge : (729:ℝ) ≤ D := by
    have big : (31:ℝ)^2 ≤ x^2 := by gcongr
    have r : (d:ℝ) ≤ D := by exact_mod_cast (by omega : d ≤ D)
    linarith only [r,mul_le_mul big lp zero_le_one (sq_nonneg x),square]
  have six : 6 ≤ log D := by
    rw [le_log_iff_exp_le posD,show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ huge
    exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 6).trans
      (by norm_num)
  let u : Scale := ⟨D,by omega,six,16/(x+12),by positivity,
    (div_le_iff₀ (by positivity)).mpr (by linarith), false,by simp⟩
  refine ⟨u,rfl,rfl,?_⟩
  have r := budget six large
  rw [square,val] at r
  exact r

/-- Repeated and empty labels are allowed. No bound on the number of vertices. -/
theorem degree_rank (hr : 2 ≤ r) (hd : 2 ≤ d)
    (rank : ∀ e ∈ Y, (H e).card ≤ r) (deg : ∀ v, degree H Y v ≤ d) :
    Lead H Y (width d ((r-1)*d+1)) := by
  let D := (r-1)*d+1
  have dd : d+1 ≤ D := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
  unfold width
  rw [min_def]
  split
  · exact easy deg
  rename_i h
  obtain ⟨u,eq,mode,k⟩ := parameters hd dd (lt_of_not_ge h)
  have b : Bounded u (shadow H Y) := fun v => (shadow_size rank deg v).trans_eq eq.symm
  apply u.win H _ b (local_shadow _ _) (by simp [mode]) deg
  simpa only [Scale.limit,mode,Bool.false_eq_true,ite_false,show (6:ℝ)+6=12 by norm_num] using k

end
end Half.Root
