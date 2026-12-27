import Half.Partition
namespace Half.Rows
open Finset Par
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {F X : Finset (Sym2 V)}
  {C : Finset V} {p x : V → ℝ} {s : Ratios V} {e : Sym2 V} (U : Rows V d)

lemma stable (hd : 47 ≤ Real.log d) (hp : Pos p) {P : Finset (Finset V)}
    (partition : Partition P) (minP : U.total F p P = U.J F p) (hc : C ∈ P)
    (al : allowed d C m) (ok : Feasible d C p s x)
    (eq : U.part F p C = U.block F C p m s x) : U.Stable F C p m s x := by
  intro S sub _ k le size
  let R := C \ S
  have h := (U.optimal F p).2 _ (partition.divide hc sub)
  have ins (A : Finset V) (B : Finset (Finset V)) :
      ∑ D ∈ insert A B, U.part F p D ≤ U.part F p A + ∑ D ∈ B, U.part F p D := by
    by_cases ha : A ∈ B
    · rw [insert_eq_of_mem ha]
      exact le_add_of_nonneg_left (U.part_nn hd hp _ _)
    rw [sum_insert ha]
  have q : ∑ D ∈ divide P C S, U.part F p D ≤
      U.part F p S + (U.part F p R + ∑ D ∈ P.erase C, U.part F p D) :=
    (ins _ _).trans (add_le_add_right (ins _ _) _)
  have h1 := U.part_le (F:=F) hd hp (show allowed d S k from ⟨le.trans al.1,size⟩)
    (show Feasible d S p s p from ⟨ok.1,fun j hj => ⟨hp j,hp.le_total hj⟩⟩)
  have h2 := U.part_le (F:=F) hd hp
    (show allowed d R m from ⟨al.1,(card_le_card sdiff_subset).trans al.2⟩)
    (ok.restrict_to hp sdiff_subset)
  have u := sum_erase_add (f:=U.part F p) (s:=P) hc
  have t := toll_divide (P:=P) (C:=C) hp S F
  rw [← minP] at h
  unfold total at h
  dsimp only [R] at *
  linarith only [h,q,h1,h2,u,t,eq]

omit [Fintype V] in
lemma forecast_congr {t : Ratios V} {y : V → ℝ}
    (term : ∀ j ∈ C, x j = y j) (rat : ∀ i, 1 ≤ i → i ≤ m → ∀ j ∈ C, s i j = t i j)
    (j : V) (hj : j ∈ C) : U.forecast C s m x j = U.forecast C t m y j := by
  induction m generalizing x y with
  | zero => exact term j hj
  | succ m ih =>
    rw [forecast,forecast]
    apply ih _ (fun i hi le => rat i hi (by omega))
    intro v hv
    rw [step,step,rat _ (by omega) le_rfl _ hv]
    exact congrArg (fun z => z / t (m+1) v)
      (sum_congr rfl fun k hk => term k (mem_inter.mp hk).1)

/-- The forecast bound for every minimizing partition and every optimal
    choice of controls on the part, including at ties in its maximum. -/
theorem every_minimizer (hd : 47 ≤ Real.log d) (b : Board d X) (sub : F ⊆ X)
    (hp : Pos p) {P : Finset (Finset V)} (partition : Partition P)
    (minP : (original X b hd).total F p P = (original X b hd).J F p) (hc : C ∈ P)
    (al : allowed d C m) (ok : Feasible d C p s x)
    (eq : (original X b hd).part F p C = (original X b hd).block F C p m s x)
    (j : V) (hj : j ∈ C) :
    (1-2*eps d)*p j ≤ (original X b hd).forecast C s m x j ∧
      (original X b hd).forecast C s m x j ≤ p j := by
  let M := original X b hd
  have box := M.projected (C:=C) hp s x
  have le := M.part_le (F:=F) hd hp al (M.feasible hp box)
  rw [eq,block,block] at le
  obtain ⟨term,rat⟩ := (M.projection (F:=F) hp ok m).rigid (le_of_add_le_add_left le)
  have cuts := M.cuts hd hp ok al.2 (M.stable hd hp partition minP hc al ok eq)
  have h := M.accurate hd hp (cuts.growth hd hp b sub) box j hj
  rwa [M.forecast_congr term rat j hj] at h

lemma deletion (he : e ∈ F) :
    toll (U.best F p) p e +
      ∑ C ∈ U.best F p, (U.part F p C - U.part (F.erase e) p C) ≤ U.J F p - U.J (F.erase e) p := by
  have h := (U.optimal (F.erase e) p).2 _ (U.optimal F p).1
  rw [sum_sub_distrib]
  have eq := sum_erase_add F (f:=toll (U.best F p) p) he
  unfold total at h
  rw [J,total]
  linarith

lemma crossing (hd : 47 ≤ Real.log d) (hp : Pos p) (he : e ∈ F) :
    toll (U.best F p) p e ≤ U.J F p - U.J (F.erase e) p :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    sub_nonneg.mpr (U.part_sub hd hp (erase_subset e F) _))).trans (U.deletion he)

lemma J_erase (hd : 47 ≤ Real.log d) (hp : Pos p) (he : e ∈ F) :
    U.J (F.erase e) p ≤ U.J F p :=
  sub_nonneg.mp ((toll_nn hp _ _).trans (U.crossing hd hp he))

lemma inside_drop (hd : 47 ≤ Real.log d) (hp : Pos p) (he : e ∈ F) (hc : C ∈ U.best F p) :
    U.part F p C - U.part (F.erase e) p C ≤ U.J F p - U.J (F.erase e) p := by
  apply le_trans _ (U.deletion he)
  apply le_add_of_nonneg_of_le (toll_nn hp _ _)
  exact single_le_sum (f:=fun A => U.part F p A - U.part (F.erase e) p A)
    (fun _ _ => sub_nonneg.mpr (U.part_sub hd hp (erase_subset e F) _)) hc

theorem accuracy (hd : 47 ≤ Real.log d) (b : Board d X) :
    Accuracy X (eps d) (original X b hd).J (region d) := by
  let M := original X b hd
  intro F sub u v he p hp
  by_cases h : covered (M.best F p) s(u,v)
  · obtain ⟨C,hc,both⟩ := h
    obtain ⟨hu,hv⟩ := inside_mk.mp both
    obtain ⟨m,s,x,al,hbox,eq⟩ := M.part_min hd hp F C
    have ok := M.feasible hp hbox
    have ex := M.cuts hd hp ok al.2 (M.stable hd hp (M.optimal F p).1 rfl hc al ok eq)
    refine Or.inr ⟨C,hu,hv,⟨m,ex⟩,fun t ht alt => ?_⟩
    apply le_trans _ (M.inside_drop hd hp he hc)
    rw [eq]
    apply le_trans _ (sub_le_sub_left (M.part_le hd hp al ok) _)
    rw [block,block,add_sub_add_left_eq_sub]
    exact M.drop hd hp (ex.growth hd hp b sub) hbox he hu hv ht alt
  left
  have k := M.crossing hd hp he
  rw [toll,ite_eq_right h,ce_mk] at k
  exact k

end
end Half.Rows
