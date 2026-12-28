import Proof.V19DepthLift51

/-! # The action-preserving derived isomorphism of Proposition 5.1 -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

open Postnikov
open scoped Classical

lemma empty_cov (m i : ℕ) (hi : 0 < i) :
    IsZero (Hyper.H (C 0 m) i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Module.support_eq_empty_iff (R := R 0 m)).mp
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  cases i with
  | zero => omega
  | succ i =>
    apply Edge.cube_avoid (X := covCube 0 m) p _ hp
    apply stalk_exact _ i
    have he : (PrimeStratum p.asIdeal).hits = ∅ := by
      ext k
      simp
    simp [he]

lemma empty_twist (m i : ℕ) (hi : 0 < i) :
    IsZero (Hyper.H (T 0 m) i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Module.support_eq_empty_iff (R := R 0 m)).mp
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨_,j,_⟩ := (Edge.twist_geometry i hi p hp).1
  exact Fin.elim0 j

lemma cc_all : Separated (image (C n m)) (image (C n m)) m := by
  cases n with
  | succ n => exact cc
  | zero =>
    intro i hi _
    exact ⟨((singleFunctor _ i).map_isZero (empty_cov m i hi)).eq_of_src⟩

lemma tc_all : Separated (image (T n m)) (image (C n m)) (count n m) := by
  cases n with
  | succ n => exact tc
  | zero =>
    intro i hi _
    exact ⟨((singleFunctor _ i).map_isZero (empty_twist m i hi)).eq_of_src⟩

lemma backward_all (n m : ℕ) :
    Unobstructed (tAct (n := n) (m := m)) cAct (count n m) := by
  cases n with
  | succ n => exact backward _ _
  | zero =>
    intro i hi _ z _
    exact ((singleFunctor _ ((i : ℤ)+1)).map_isZero (empty_twist m i hi)).eq_of_src _ _

theorem existence (n m : ℕ) :
    ∃ E : image (C n m) ≅ image (T n m),
      (homologyFunctor _ 0).map E.hom = (degreeZero n m).hom ∧
      ∀ j, cAct j ≫ E.hom = E.hom ≫ tAct j := by
  have : (image (C n m)).IsLE m := le_cube (covCube n m)
  have : (image (T n m)).IsLE (count n m) := le_cover (twist m Finset.univ)
  exact Postnikov.compare m (count n m) cc_all ct tc_all tt (forward n m) (backward_all n m)
    (degreeZero n m) (compatible n m)

def iso (n m : ℕ) : image (C n m) ≅ image (T n m) := (existence n m).choose

theorem iso_zero (n m : ℕ) : (homologyFunctor _ 0).map (iso n m).hom = (degreeZero n m).hom :=
  (existence n m).choose_spec.1

theorem iso_action (j : Action n m) : cAct j ≫ (iso n m).hom = (iso n m).hom ≫ tAct j :=
  (existence n m).choose_spec.2 j

end IsoComm.V19.Hilb.Compare
