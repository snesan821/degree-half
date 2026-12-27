import Half.Projection
namespace Half.Rows
open Finset Par
noncomputable section
variable {V : Type} [DecidableEq V] {d m : ℕ} {F : Finset (Sym2 V)} {C : Finset V}
  {p x : V → ℝ} {s : Ratios V} (U : Rows V d)

def Growth (C : Finset V) (p : V → ℝ) (m : ℕ) :=
  ∀ i, 1 ≤ i → i ≤ m → ∀ j ∈ C, G d i * p j ≤ U.mass C p i j

lemma forecast_bounds (hd : 47 ≤ Real.log d) (hp : Pos p) (gr : U.Growth C p m)
    (hl : U.low C p ≤ s) (hh : s ≤ U.high C p)
    {c : ℝ} (hc : 0 < c) (hx : ∀ j ∈ C, p j ≤ c*x j) (hx' : ∀ j ∈ C, x j ≤ p j)
    (j : V) (hj : j ∈ C) :
    p j ≤ (c * ∏ i ∈ Icc 1 m, (1+eta d i)) * U.forecast C s m x j ∧
      U.forecast C s m x j ≤ p j := by
  induction m generalizing x c with
  | zero => simpa [forecast] using And.intro (hx j hj) (hx' j hj)
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), mul_comm _ (1 + eta d (m+1)),← mul_assoc,forecast]
    have e := eta_pos hd (m+1)
    apply ih (fun i hi le => gr i hi (by omega)) (by positivity) _ (fun k _ =>
      U.step_upper hp hl hx' _ k)
    intro k hk
    have h := gr (m+1) (by omega) le_rfl k hk
    have h1 := hh (m+1) k
    rw [high,low,max_eq_right ((le_div_iff₀ (hp k)).mpr h)] at h1
    have h2 := U.mass_mono hx (m+1) k
    simp only [mass,← mul_sum] at h2
    rw [step,← mul_div_assoc,le_div_iff₀ ((U.low_pos C p _ _).trans_le (hl _ _))]
    calc
      _ ≤ p k * ((1 + eta d (m+1)) * (U.mass C p (m+1) k / p k)) :=
        mul_le_mul_of_nonneg_left h1 (hp k).le
      _ = (1 + eta d (m+1)) * U.mass C p (m+1) k := by have := hp k; field_simp
      _ ≤ (1 + eta d (m+1)) * (c * U.mass C x (m+1) k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

lemma accurate (hd : 47 ≤ Real.log d) (hp : Pos p) (gr : U.Growth C p m)
    (box : (s,x) ∈ U.box C p) (j : V) (hj : j ∈ C) :
    (1-2*eps d)*p j ≤ U.forecast C s m x j ∧ U.forecast C s m x j ≤ p j := by
  have he : 0 < 1 + eps d := by have := U.pos; positivity
  obtain ⟨lo,hi⟩ := U.forecast_bounds hd hp gr box.1.1 box.2.1 he
    (fun k _ => by rw [mul_comm]; exact (div_le_iff₀ he).mp (box.1.2 k)) (fun k _ => box.2.2 k) j hj
  have pos : 0 < (1+eps d) * ∏ i ∈ Icc 1 m, (1+eta d i) :=
    mul_pos he (prod_pos fun i _ => add_pos zero_lt_one (eta_pos hd i))
  refine ⟨le_of_mul_le_mul_left (le_trans ?_ lo) pos,hi⟩
  rw [← mul_assoc,mul_comm _ (1-2*eps d)]
  exact mul_le_of_le_one_left (hp j).le (loss hd m)

/-- Deletion comparison for the same part before re-minimizing, including
    the case when the attacked edge was the only internal edge. -/
lemma drop (hd : 47 ≤ Real.log d) (hp : Pos p) (gr : U.Growth C p m)
    (box : (s,x) ∈ U.box C p) {u v : V} (he : s(u,v) ∈ F) (hu : u ∈ C) (hv : v ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (alt : ∀ f ∈ F.erase s(u,v), Inside C f → pe p f ≤ t) :
    (1-2*eps d) * pe p s(u,v) - t ≤
    U.charge F C p m s x - U.charge (F.erase s(u,v)) C p m s x := by
  let z := U.forecast C s m x
  have lo := (peak_spec (internal F C) z).2 s(u,v) (mem_internal.mpr ⟨he,
    by intro k hk; rcases Sym2.mem_iff.mp hk with rfl|rfl <;> assumption⟩)
  have hi : peak (internal (F.erase s(u,v)) C) z ≤ t := by
    apply peak_le ht
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro he'
      obtain ⟨hf,hc⟩ := mem_internal.mp he'
      exact (add_le_add (U.accurate hd hp gr box i (hc i (by simp))).2
        (U.accurate hd hp gr box j (hc j (by simp))).2).trans (alt _ hf hc)
  rw [pe_mk] at lo
  unfold charge top
  rw [pe_mk]
  unfold z at lo hi
  linarith only [hi,lo,(U.accurate hd hp gr box u hu).1,(U.accurate hd hp gr box v hv).1]

end
end Half.Rows
