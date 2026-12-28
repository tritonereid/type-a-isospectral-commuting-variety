import Proof.V24DepthInputAffine
import Proof.V24RingedTensor

/-!
# Computing projective dimension of geometric stalks on affine opens

The change of rings attached to an open immersion is an equivalence at
the stalk. Use the pullback formula for stalks to pass to the actual
geometric local ring, independently of the affine chart.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open AlgebraicGeometry Scheme.Modules Support
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] RingHomInvPair.of_ringEquiv in
lemma dimension_restrict (e : R ≃+* S) (N : ModuleCat.{0} S) :
    projectiveDimension ((ModuleCat.restrictScalars e.toRingHom).obj N) =
      projectiveDimension N := by
  let M := (ModuleCat.restrictScalars e.toRingHom).obj N
  let f : M ≃ₛₗ[RingHomClass.toRingHom e] N :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e (M:=M) (N:=N) f

lemma dimension_extend (e : R ≃+* S) (M : ModuleCat.{0} R) :
    projectiveDimension ((ModuleCat.extendScalars e.toRingHom).obj M) =
      projectiveDimension M := by
  let a := ModuleCat.extendRestrictScalarsAdj.{0,0,0} e.toRingHom
  let b := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction
  exact (projectiveDimension_eq_of_iso ((a.leftAdjointUniq b).app M)).trans
    (dimension_restrict e.symm M)

variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]

lemma open_dimension (x : X) (M : Y.Modules) :
    projectiveDimension ((linearStalk x).obj (M.restrict j)) =
      projectiveDimension ((linearStalk (j x)).obj M) := by
  let u := ((linearStalk x).mapIso ((restrictFunctorIsoPullback j).app M)) ≪≫
    (Ringed.tensorIso j x).app M
  exact (projectiveDimension_eq_of_iso u).trans
    (dimension_extend (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv _)

lemma affine_dimension {A : CommRingCat.{0}} (j : Spec A ⟶ Y) [IsOpenImmersion j]
    (p : PrimeSpectrum A) (M : Y.Modules) :
    projectiveDimension ((linearStalk (j p)).obj M) =
      projectiveDimension ((Support.point p).obj (M.restrict j)) := by
  rw [← open_dimension j p M]
  exact (dimension_restrict (StructureSheaf.stalkIso A p).toRingEquiv _).symm

end IsoComm.V23.DepthInput
