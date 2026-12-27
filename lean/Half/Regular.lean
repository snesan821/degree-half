import Half.OneHalf
import Half.Endgame
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Half
open Finset Filter Topology
noncomputable section

def errorTerm (d : ℕ) := 1400 * (d:ℝ)^((3:ℝ)/4) * Real.log d

lemma bound_twice (d : ℕ) : bound d = 2 * errorTerm d := by unfold bound errorTerm; ring

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ} {X M B : Finset (Sym2 V)}

lemma total_taken (b : Board d X) : ∑ v, taken X v = 2 * (X.card:ℝ) := by
  have e (x : Sym2 V) : pe (fun _ => 1) x = 2 :=
    x.inductionOn fun _ _ => by rw [pe_mk]; norm_num
  simpa [e,mul_comm] using (incidence_sum b (fun _ => 1)).symm

variable [Nonempty V]

lemma average (b : Board d X) (reg : ∀ v, taken X v = d) (h : Position X ∅ M B) :
    ∃ v, (d:ℝ)/2 ≤ taken M v := by
  by_contra! low
  have k : (∑ v, taken M v) < ∑ v, taken B v := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro v _
    linarith [h.sum v,reg v,low v]
  have eq := h.exhausted
  rw [total_taken (b.sub (eq ▸ subset_union_left : M ⊆ X)),
    total_taken (b.sub (eq ▸ subset_union_right : B ⊆ X))] at k
  linarith [show (B.card:ℝ) ≤ M.card by exact_mod_cast h.count]

/-- All integer scores Maker can force on the given board. -/
def scores (X : Finset (Sym2 V)) : Set ℕ :=
  {n | Attains (fun A _ => ∃ v, (n:ℝ) ≤ taken A v) X ∅ ∅}

def value (X : Finset (Sym2 V)) := sSup (scores X)

theorem regular (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree d) :
    value G.edgeFinset ∈ scores G.edgeFinset ∧
    (d:ℝ)/2 ≤ value G.edgeFinset ∧
    (value G.edgeFinset : ℝ) ≤ (d:ℝ)/2 + errorTerm d := by
  have deg : ∀ v, G.degree v ≤ d := fun v => (reg.degree_eq v).le
  have b := graph_board G deg
  have count (v : V) : taken G.edgeFinset v = d := by
    rw [taken,← G.incidenceFinset_eq_filter,G.card_incidenceFinset_eq_degree,reg.degree_eq]
  have lo : ⌈(d:ℝ)/2⌉₊ ∈ scores G.edgeFinset := by
    apply Attains.of_all _ (begin_play _)
    intro A D pos
    obtain ⟨v,hv⟩ := average b count pos
    refine ⟨v,?_⟩
    unfold taken at *
    exact_mod_cast Nat.ceil_le.mpr hv
  have defends : Defends (fun A _ => ∀ v, taken A v ≤ (d:ℝ)/2 + errorTerm d)
      G.edgeFinset ∅ ∅ := by
    apply (one_half d hd V G deg).defend _ (begin_play _)
    intro A D pos safe v
    linarith [pos.sum v,count v,safe v,bound_twice d]
  have hi (n : ℕ) (h : n ∈ scores G.edgeFinset) : (n:ℝ) ≤ (d:ℝ)/2 + errorTerm d := by
    obtain ⟨A,D,⟨v,hv⟩,ok⟩ := Attains.meet h defends
    exact hv.trans (ok v)
  have bd : BddAbove (scores G.edgeFinset) := by
    refine ⟨⌈(d:ℝ)/2 + errorTerm d⌉₊,fun n hn => ?_⟩
    exact_mod_cast (hi n hn).trans (Nat.le_ceil _)
  have hv := Nat.sSup_mem ⟨_,lo⟩ bd
  exact ⟨hv,Nat.ceil_le.mp (le_csSup bd lo),hi _ hv⟩

lemma relative_error : Tendsto (fun d : ℕ => errorTerm d / d) atTop (𝓝 0) := by
  have t := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (1400:ℝ)
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  change 1400 * (Real.log d / (d:ℝ)^((1:ℝ)/4)) = _
  unfold errorTerm
  rw [show (3:ℝ)/4 = 1 - 1/4 by norm_num,Real.rpow_sub h,Real.rpow_one]
  field_simp

theorem uniform_half {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj], G.IsRegularOfDegree d →
      |(value G.edgeFinset : ℝ)/d - 1/2| < δ := by
  filter_upwards [eventually_ge_atTop 2,relative_error.eventually (gt_mem_nhds hδ)] with d hd he
  intro W _ _ _ G _ reg
  obtain ⟨_,lo,hi⟩ := regular hd G reg
  have h : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [abs_lt]
  rw [div_lt_iff₀ h] at he
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ h]
    linarith [mul_pos hδ h]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ h]
  linarith

end
end Half
