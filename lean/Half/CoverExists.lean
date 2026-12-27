import Half.Covering

/-! Small codes with a given covering radius exist. The greedy argument: some word covers at
least the average share of the words that are still uncovered. -/
namespace Half.Root
open Finset
variable {d : ℕ}

/-- The number of words of length `d` with at most `R` entries `true`. -/
def ballSize (d R : ℕ) : ℕ :=
  (univ.filter fun y : Fin d → Bool => (univ.filter fun i => y i = true).card ≤ R).card

lemma ballSize_le (d R : ℕ) : ballSize d R ≤ 2^d := by
  unfold ballSize
  refine (card_filter_le _ _).trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

private lemma xor_ne (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> simp

private lemma ne_xor (a b : Bool) : a ≠ xor a b ↔ b = true := by
  cases a <;> cases b <;> simp

/-- Every ball of radius `R` has the same size. -/
lemma cball_card (R : ℕ) (u : Fin d → Bool) :
    (univ.filter fun c : Fin d → Bool => (univ.filter fun i => u i ≠ c i).card ≤ R).card
      = ballSize d R := by
  unfold ballSize
  apply card_bij' (fun c _ i => xor (u i) (c i)) (fun y _ i => xor (u i) (y i))
  · intro c hc
    have h := (mem_filter.mp hc).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : (univ.filter fun i => xor (u i) (c i) = true) = univ.filter fun i => u i ≠ c i := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact xor_ne _ _
    rw [e]
    exact h
  · intro y hy
    have h := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have e : (univ.filter fun i => u i ≠ xor (u i) (y i)) = univ.filter fun i => y i = true := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ne_xor _ _
    rw [e]
    exact h
  · intro c _
    funext i
    show xor (u i) (xor (u i) (c i)) = c i
    cases u i <;> cases c i <;> rfl
  · intro y _
    funext i
    show xor (u i) (xor (u i) (y i)) = y i
    cases u i <;> cases y i <;> rfl

/-- Some word is within `R` of at least the average share of `U`. -/
lemma best_word (R : ℕ) (U : Finset (Fin d → Bool)) :
    ∃ c : Fin d → Bool, U.card * ballSize d R ≤
      2^d * (U.filter fun u => (univ.filter fun i => u i ≠ c i).card ≤ R).card := by
  by_contra h
  push Not at h
  have total : ∑ c : Fin d → Bool,
      (U.filter fun u => (univ.filter fun i => u i ≠ c i).card ≤ R).card =
      U.card * ballSize d R := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    rw [sum_congr rfl (fun u _ => cball_card R u)]
    simp
  have lt : ∑ c : Fin d → Bool,
      2^d * (U.filter fun u => (univ.filter fun i => u i ≠ c i).card ≤ R).card <
      ∑ _c : Fin d → Bool, U.card * ballSize d R :=
    sum_lt_sum_of_nonempty univ_nonempty fun c _ => h c
  rw [← mul_sum,total,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    smul_eq_mul] at lt
  exact lt_irrefl _ lt

/-- After `k` greedy steps few words are uncovered. -/
lemma greedy (R k : ℕ) : ∃ C : Finset (Fin d → Bool), C.card ≤ k ∧
    (univ.filter fun y : Fin d → Bool =>
      ¬ ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R).card * (2^d)^k ≤
      2^d * (2^d - ballSize d R)^k := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    simp [card_univ]
  | succ k ih =>
    obtain ⟨C,hC,hU⟩ := ih
    obtain ⟨c,hc⟩ := best_word R
      (univ.filter fun y : Fin d → Bool => ¬ ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R)
    refine ⟨insert c C,(card_insert_le c C).trans (by omega),?_⟩
    generalize hUd : (univ.filter fun y : Fin d → Bool =>
      ¬ ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R) = U at hU hc
    have same : (univ.filter fun y : Fin d → Bool =>
        ¬ ∃ c' ∈ insert c C, (univ.filter fun i => y i ≠ c' i).card ≤ R) =
        U.filter fun u => ¬ (univ.filter fun i => u i ≠ c i).card ≤ R := by
      rw [← hUd]
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      constructor
      · intro h
        exact ⟨fun ⟨c',hc',k⟩ => h ⟨c',Or.inr hc',k⟩,fun k => h ⟨c,Or.inl rfl,k⟩⟩
      · rintro ⟨h1,h2⟩ ⟨c',rfl|hc',k⟩
        · exact h2 k
        · exact h1 ⟨c',hc',k⟩
    rw [same]
    have split := card_filter_add_card_filter_not (s:=U)
      (fun u => (univ.filter fun i => u i ≠ c i).card ≤ R)
    generalize (U.filter fun u => (univ.filter fun i => u i ≠ c i).card ≤ R).card = a at hc split
    generalize (U.filter fun u => ¬ (univ.filter fun i => u i ≠ c i).card ≤ R).card = b at split ⊢
    have vle := ballSize_le d R
    generalize ballSize d R = v at hc vle hU ⊢
    generalize (2:ℕ)^d = t at hc vle hU ⊢
    have h1 : b * t + U.card * v ≤ U.card * t := by
      have e : U.card * t = a * t + b * t := by rw [← split]; ring
      nlinarith [hc]
    have h2 : b * t ≤ U.card * (t - v) := by
      rw [Nat.mul_sub]
      omega
    calc b * t^(k+1) = (b * t) * t^k := by ring
      _ ≤ (U.card * (t - v)) * t^k := Nat.mul_le_mul_right _ h2
      _ = (t - v) * (U.card * t^k) := by ring
      _ ≤ (t - v) * (t * (t - v)^k) := Nat.mul_le_mul_left _ hU
      _ = t * (t - v)^(k+1) := by ring

/-- A code with at most `n` words and covering radius at most `R` exists as soon as
`2^d (2^d - ballSize d R)^n < (2^d)^n`. -/
theorem cover_exists (R n : ℕ) (h : 2^d * (2^d - ballSize d R)^n < (2^d)^n) :
    ∃ C : Finset (Fin d → Bool), C.card ≤ n ∧
      ∀ y : Fin d → Bool, ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R := by
  obtain ⟨C,hC,hU⟩ := greedy (d:=d) R n
  refine ⟨C,hC,fun y => ?_⟩
  by_contra hy
  have pos : 0 < (univ.filter fun y : Fin d → Bool =>
      ¬ ∃ c ∈ C, (univ.filter fun i => y i ≠ c i).card ≤ R).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have big := Nat.le_mul_of_pos_left ((2^d)^n) pos
  omega

end Half.Root
