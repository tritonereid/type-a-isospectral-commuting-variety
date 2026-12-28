import Proof.V23BasisIso

/-! # A quasi-isomorphism test on principal opens -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}

section
open HomologicalComplex

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  {K L : CochainComplex A ℕ} (f : K ⟶ L) (F : A ⥤ B) [F.Additive]
  [F.PreservesHomology]

lemma mapped_criterion (i : ℕ) :
    QuasiIsoAt ((F.mapHomologicalComplex _).map f) i ↔ IsIso (F.map (homologyMap f i)) := by
  let S := shortComplexFunctor A (ComplexShape.up ℕ) i
  let g : ShortComplex.LeftHomologyMapData (S.map f)
      (S.obj K).leftHomologyData (S.obj L).leftHomologyData := default
  rw [quasiIsoAt_iff]
  change ShortComplex.QuasiIso (F.mapShortComplex.map (S.map f)) ↔
    IsIso (F.map (ShortComplex.homologyMap (S.map f)))
  refine (g.quasiIso_map_iff F).trans ?_
  rw [g.homologyMap_eq, Functor.map_comp, Functor.map_comp,
    isIso_comp_left_iff, isIso_comp_right_iff]

end

abbrev forgetM (R : CommRingCat.{0}) :=
  SheafOfModules.forget.{0} (Spec R).ringCatSheaf

abbrev backM (R : CommRingCat.{0}) :=
  PresheafOfModules.sheafification.{0} (𝟙 (Spec R).ringCatSheaf.obj)

abbrev underlying (R : CommRingCat.{0}) :=
  PresheafOfModules.toPresheaf.{0} (Spec R).ringCatSheaf.obj

abbrev atOpen (U : (Spec R).Opens) :=
  underlying R ⋙ (evaluation _ _).obj (.op U)

lemma basis_test {P Q : PresheafOfModules.{0} (Spec R).ringCatSheaf.obj}
    (f : P ⟶ Q) (h : ∀ r : R, IsIso ((atOpen (R := R) (basicOpen r)).map f)) :
    IsIso ((backM R).map f) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{0} (Spec R).ringCatSheaf)]
  exact basis_sheaf (X := (Spec R).toTopCat) isBasis_basic_opens ((underlying R).map f)
    (by rintro U ⟨r,rfl⟩;exact h r)

lemma presheaf_test {K L : CochainComplex (PresheafOfModules.{0} (Spec R).ringCatSheaf.obj) ℕ}
    (f : K ⟶ L) (h : ∀ r : R, QuasiIso (((atOpen (R := R) (basicOpen r)).mapHomologicalComplex _).map f)) :
    QuasiIso (((backM R).mapHomologicalComplex _).map f) := by
  let : (backM R).Additive := Functor.additive_of_preserves_binary_products _
  let (U : (Spec R).Opens) : (atOpen (R := R) U).Additive :=
    Functor.additive_of_preserves_binary_products _
  constructor
  intro i
  rw [mapped_criterion]
  exact basis_test _ fun r =>
    (mapped_criterion _ (atOpen (R := R) (basicOpen r)) i).mp ((h r).quasiIsoAt i)

end IsoComm.V23.Affine
