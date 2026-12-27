import Half.Forecast

namespace Half
open Finset Par
noncomputable section
variable {V : Type} [DecidableEq V] {d m : ℕ} {F : Finset (Sym2 V)} {C : Finset V}
  {p x : V → ℝ} {s : Ratios V}

def terms (d m : ℕ) (C : Finset V) (p x : V → ℝ) :=
  ∑ j ∈ C, terminal (a d (m+1)) (p j) (∑ k ∈ C, p k) (x j)

def Feasible (d : ℕ) (C : Finset V) (p : V → ℝ) (s : Ratios V) (x : V → ℝ) :=
  Valid d s ∧ ∀ j ∈ C, 0 < x j ∧ x j ≤ ∑ k ∈ C, p k

omit [DecidableEq V] in
lemma Pos.total (hp : Pos p) (ne : C.Nonempty) : 0 < ∑ j ∈ C, p j :=
  sum_pos (fun j _ => hp j) ne

omit [DecidableEq V] in
lemma Pos.le_total (hp : Pos p) {i : V} (hi : i ∈ C) : p i ≤ ∑ j ∈ C, p j :=
  single_le_sum (fun j _ => (hp j).le) hi

namespace Rows
variable (U : Rows V d)

def rates (C : Finset V) (p : V → ℝ) (s : Ratios V) (m : ℕ) :=
  ∑ i ∈ Icc 1 m, ∑ j ∈ C, ratio (b d i) (p j) (U.mass C p i j) (G d i) (s i j)

def charge (F : Finset (Sym2 V)) (C : Finset V) (p : V → ℝ)
    (m : ℕ) (s : Ratios V) (x : V → ℝ) :=
  U.rates C p s m + terms d m C p x + U.top F C s m x

def low (C : Finset V) (p : V → ℝ) (i : ℕ) (j : V) :=
  max (G d i) (U.mass C p i j / p j)

def high (C : Finset V) (p : V → ℝ) (i : ℕ) (j : V) :=
  (1 + eta d i) * U.low C p i j

def box (C : Finset V) (p : V → ℝ) : Set (Ratios V × (V → ℝ)) :=
  Set.Icc (U.low C p, fun j => p j / (1+eps d)) (U.high C p, p)

lemma low_pos (C : Finset V) (p : V → ℝ) (i : ℕ) (j : V) : 0 < U.low C p i j :=
  lt_max_of_lt_left (G_pos _ _)

lemma low_le (C : Finset V) (p : V → ℝ) (i : ℕ) (j : V) :
    U.low C p i j ≤ U.high C p i j := by
  have he := U.pos
  exact le_mul_of_one_le_left (U.low_pos _ _ _ _).le
    (le_add_of_nonneg_right (by unfold eta; positivity))

lemma feasible (hp : Pos p) (h : (s,x) ∈ U.box C p) : Feasible d C p s x := by
  have he := U.pos
  refine ⟨fun i _ j => (le_max_left _ _).trans (h.1.1 i j), fun j hj =>
    ⟨(div_pos (hp j) (by positivity : 0 < 1+eps d)).trans_le (h.1.2 j),
      (h.2.2 j).trans (hp.le_total hj)⟩⟩

def project (C : Finset V) (p : V → ℝ) (s : Ratios V) (i : ℕ) (j : V) :=
  clampTo (U.low C p i j) (U.high C p i j) (s i j)

def trim (d : ℕ) (p x : V → ℝ) (j : V) := clampTo (p j/(1+eps d)) (p j) (x j)

lemma projected (hp : Pos p) (s : Ratios V) (x : V → ℝ) :
    (U.project C p s,trim d p x) ∈ U.box C p := by
  have h := fun i j => clamp_mem (U.low_le C p i j) (s i j)
  have k := fun j => clamp_mem (div_le_self (hp j).le (le_add_of_nonneg_right U.pos.le :
    1 ≤ 1+eps d)) (x j)
  exact ⟨⟨fun i j => (h i j).1,fun j => (k j).1⟩,fun i j => (h i j).2,fun j => (k j).2⟩

lemma step_upper (hp : Pos p) (hl : U.low C p ≤ s) (hx : ∀ j ∈ C, x j ≤ p j)
    (i : ℕ) (j : V) : U.step C s i x j ≤ p j := by
  have pos := (U.low_pos C p i j).trans_le (hl i j)
  rw [step,div_le_iff₀ pos,mul_comm]
  exact (U.mass_mono hx i j).trans ((div_le_iff₀ (hp j)).mp ((le_max_right _ _).trans (hl i j)))

/-- Replace all ratios at once, working back from the last level. -/
lemma rates_project (hp : Pos p) (hs : Valid d s) (m : ℕ)
    (hx : ∀ j ∈ C, 0 ≤ x j) (hxp : ∀ j ∈ C, x j ≤ p j) :
    Sharp (U.rates C p (U.project C p s) m + U.top F C (U.project C p s) m x)
      (U.rates C p s m + U.top F C s m x)
      (∀ i, 1 ≤ i → i ≤ m → ∀ j ∈ C, U.project C p s i j = s i j) := by
  induction m generalizing x with
  | zero =>
    refine ⟨by simp [rates,top,forecast],fun _ i hi le => ?_⟩
    omega
  | succ m ih =>
    let r := U.project C p s
    let y := U.step C r (m+1) x
    let z := U.step C s (m+1) x
    have hl : U.low C p ≤ r := (U.projected (C:=C) hp s x).1.1
    have hy : ∀ j ∈ C, 0 ≤ y j := fun j _ =>
      div_nonneg (U.mass_nn hx _ _) ((U.low_pos _ _ _ _).trans_le (hl _ _)).le
    have k := ih hy (fun j _ => U.step_upper hp hl hxp _ j)
    have shift := U.top_shift (F:=F) (C:=C) hs m z y
    have gains := Sharp.sum (C:=C) (fun j _ =>
      ratio_project (p:=p j) (hp j) (U.mass_nn hx (m+1) j) (U.mass_mono hxp _ _)
        (G_pos d (m+1)) (hs _ (by omega) j)
        (div_pos U.pos (by positivity) : 0 < eta d (m+1))
        ((div_le_self U.pos.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans U.small)
        (L_pos d (m+1)) (rfl : b d (m+1) = _))
    rw [sum_add_distrib] at gains
    have expand (t : Ratios V) : U.rates C p t (m+1) = U.rates C p t m +
        ∑ j ∈ C, ratio (b d (m+1)) (p j) (U.mass C p (m+1) j) (G d (m+1)) (t (m+1) j) :=
      sum_Icc_succ_top (by omega) _
    rw [expand,expand s]
    change Sharp (_ + U.top F C r m y) (_ + U.top F C s m z) _
    dsimp only [r,y,z,project,high,low,step,eta] at *
    refine ⟨by linarith only [k.le,shift,gains.le], fun eq i hi le => ?_⟩
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact gains.rigid (by linarith only [k.le,shift,eq])
    exact k.rigid (by linarith only [gains.le,shift,eq]) i hi (by omega)

theorem projection (hp : Pos p) (ok : Feasible d C p s x) (m : ℕ) :
    Sharp (U.charge F C p m (U.project C p s) (trim d p x)) (U.charge F C p m s x)
      ((∀ j ∈ C, trim d p x j = x j) ∧
        ∀ i, 1 ≤ i → i ≤ m → ∀ j ∈ C, U.project C p s i j = s i j) := by
  have box := U.projected (C:=C) hp s x
  have k := U.rates_project (F:=F) hp ok.1 m
    (fun j hj => ((U.feasible hp box).2 j hj).1.le) (fun j _ => box.2.2 j)
  have shift := U.top_shift (C:=C) (F:=F) ok.1 m x (trim d p x)
  have gains : Sharp (terms d m C p (trim d p x) +
      (∑ j ∈ C, 2*L d (m+1)*max 0 (trim d p x j - x j))) (terms d m C p x)
      (∀ j ∈ C, trim d p x j = x j) := by
    unfold terms
    rw [← sum_add_distrib]
    exact Sharp.sum fun j hj => terminal_project (hp j) (hp.total ⟨j,hj⟩) (ok.2 j hj).1
      U.pos (L_pos _ _) rfl
  unfold charge
  refine ⟨by linarith only [k.le,shift,gains.le],fun eq => ⟨?_,?_⟩⟩
  · exact gains.rigid (by linarith only [eq,k.le,shift])
  exact k.rigid (by linarith only [eq,gains.le,shift])

end Rows
end
end Half
