import Half.Shell
namespace Half
open Finset Real Par
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {d m : ℕ} {F : Finset (Sym2 V)}
  {C : Finset V} {p u : V → ℝ} {v : V}

/-- Simplicity lets us charge each neighbor once, with no factor of d. -/
lemma first_shell (hp : Pos p) (F : Finset (Sym2 V)) (v : V) (u : V → ℝ) :
    cut F p {v} * (u v)^2 ≤ 2 * energy F p u + 2 * T p u (ball F v 1) := by
  classical
  let I := neighbors F v
  let f := fun w => s(v,w)
  have inj : Set.InjOn f I := by
    intro i _ j _ h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    exact h.2.trans h.1
  have sub : I.image f ⊆ F := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    exact mem_neighbors.mp hw
  have cost : cut F p {v} ≤ ∑ j ∈ I, ce p (f j) := by
    unfold cut
    rw [← sum_image inj (f:=ce p)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hp.ce e)
    intro e he
    obtain ⟨hf,⟨i,hi,hv⟩,_⟩ := mem_filter.mp he
    obtain rfl := mem_singleton.mp hv
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hi
    exact mem_image.mpr ⟨w,mem_neighbors.mpr hf,rfl⟩
  have en : ∑ j ∈ I, ce p (f j) * sq u (f j) ≤ energy F p u := by
    have h := energy_sub hp u sub
    unfold energy at h
    rwa [sum_image inj] at h
  have ballSub : I ⊆ ball F v 1 :=
    fun j hj => mem_ball_succ.mpr ⟨v,center _ _ _,Or.inr (mem_neighbors.mp hj)⟩
  apply (mul_le_mul_of_nonneg_right cost (sq_nonneg _)).trans
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left en zero_le_two)
    (mul_le_mul_of_nonneg_left (T_mono hp u ballSub) zero_le_two))
  unfold T
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [f,ce_mk,sq_mk]
  linarith only [mul_nonneg (le_min (hp v).le (hp i).le) (sq_nonneg (u v - 2*u i)),
    mul_le_mul_of_nonneg_right (min_le_right (p v) (p i)) (sq_nonneg (u i))]

lemma seed (hd : 47 ≤ log d) (hp : Pos p) (ex : Expanded d F p C m) (size : 2 ≤ C.card)
    (hv : v ∈ C) (en : energy (internal F C) p u ≤ 2/eps d)
    (bad : eps d < min 1 (p v) * u v) :
    d * eps d ^ 3 / 8 ≤ T p u (ball (internal F C) v 1) := by
  have ep := eps_pos hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast d_pos hd
  have c : (min 1 (p v))^2 ≤ p v := by
    rw [pow_two]
    exact (mul_le_of_le_one_left (le_min zero_le_one (hp v).le) (min_le_left _ _)).trans
      (min_le_right _ _)
  have low : eps d ^ 2 ≤ p v * (u v)^2 := by
    have h := pow_le_pow_left₀ ep.le bad.le 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right c (sq_nonneg _))
  have k := (mul_le_mul_of_nonneg_right (ex.single size v hv) (sq_nonneg (u v))).trans
    (first_shell hp _ _ _)
  have tiny : 4 / eps d ≤ d * eps d ^ 3 / 4 := by
    rw [div_le_iff₀ ep]
    linarith only [d_eps4 hd]
  rw [show 4 / eps d = 2 * (2 / eps d) by ring] at tiny
  linarith only [en,tiny,k,mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ eps d / 2 * d)]

theorem point (hd : 47 ≤ log d) (hp : Pos p) (b : Board d F)
    (ex : Expanded d F p C m) (en : energy (internal F C) p u ≤ 2/eps d)
    (half : 2*(support C u).card ≤ C.card) (hv : v ∈ C) :
    min 1 (p v) * u v ≤ eps d := by
  by_contra! bad
  have size : 2 ≤ C.card := by
    have ne : (support C u).Nonempty := by
      refine ⟨v,mem_filter.mpr ⟨hv,fun h => ?_⟩⟩
      rw [h,mul_zero] at bad
      exact (eps_pos hd).not_gt bad
    have := ne.card_pos
    omega
  let Y := internal F C
  let Z := fun j => T p u (ball Y v j)
  have lo : d * eps d ^ 3 / 8 ≤ Z 1 := seed hd hp ex size hv en bad
  have hi (j : ℕ) : Z j ≤ cap d m :=
    (T_mono hp u (ball_part hv F j)).trans (cap_bound hd hp b ex en half)
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact (cap_zero hd).not_ge (lo.trans (hi 1))
  apply (hi (r d m)).not_gt
  apply shells hd hm (T:=Z) (fun _ _ h => T_mono hp u (ball_mono _ _ h)) lo
  intro i hi' le j hj jr
  have by' := b.sub (internal_sub F C)
  have sz : (ball Y v j).card ≤ D d i :=
    (card_le_card (ball_mono _ _ jr)).trans (ball_card by' v _)
  apply shell hd hp by' en (ball_mono Y v (Nat.sub_le j 1))
  · intro a ha t ht
    have q := mem_ball_succ.mpr ⟨a,ha,Or.inr ht⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at q
  intro A sub
  have s : A ⊆ ball Y v j := sub.trans (filter_subset _ _)
  exact ex.small i hi' le _ (s.trans (ball_part hv F j)) ((card_le_card s).trans sz)

end
end Half
