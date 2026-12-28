import Proof.V23McKayDimension

/-!
# The homological dimension of a family on the plane

Over any coefficient ring, a module on the relative affine plane
which is projective over the base has projective dimension at most
two. The kernel in its cyclic presentation has dimension at most one.
This calculation also applies over singular coefficient rings.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

lemma flat_change [Algebra R S] [Module.Flat R S] (M : ModuleCat.{0} R)
    (h : HasProjectiveDimensionLE M d) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) d := by
  have hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (extendRestrictScalarsAdj.{0,0,0} (algebraMap R S))
  let P (a : Algebra R S) : Prop := HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) d
  have hp : P (algebraMap R S).toAlgebra :=
    McKay.dimension_map (extendScalars (algebraMap R S)) M h
  rw [toAlgebra_algebraMap] at hp
  exact hp

open Polynomial McKay.PolynomialStep

lemma polynomial_change (M : Type) [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M] (h : HasProjectiveDimensionLE (ModuleCat.of R M) d) :
    HasProjectiveDimensionLE (ModuleCat.of R[X] M) (d+1) := by
  let N := ModuleCat.of R[X] (PolynomialModule R M)
  let f : N ⟶ N := ModuleCat.ofHom (difference R M)
  let g : N ⟶ ModuleCat.of R[X] M := ModuleCat.ofHom (evaluate R M)
  let T := ShortComplex.mk f g (ModuleCat.hom_ext (LinearMap.ext (zero (R:=R))))
  have hs : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (McKay.PolynomialStep.exact (R:=R) (M:=M)) inj onto
  have ht := flat_change (S:=R[X]) (ModuleCat.of R M) h
  have hn : HasProjectiveDimensionLE N d :=
    hasProjectiveDimensionLE_of_linearEquiv
      (M:=ModuleCat.of R[X] (R[X] ⊗[R] M))
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M) d
  exact hs.hasProjectiveDimensionLT_X₃ (d+1) hn
    (hasProjectiveDimensionLT_of_ge N (d+1) (d+2) (by omega))

abbrev plane (R : Type) [CommRing R] := MvPolynomial (Fin 2) R

def splitPlane (R : Type) [CommRing R] : plane R ≃ₐ[R] R[X][X] :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

attribute [local instance] RingHomInvPair.of_ringEquiv in
theorem plane_dimension (M : Type) [AddCommGroup M] [Module R M] [Module (plane R) M]
    [IsScalarTower R (plane R) M] [Module.Projective R M] :
    HasProjectiveDimensionLE (ModuleCat.of (plane R) M) 2 := by
  let e := (splitPlane R).symm
  let := Module.compHom M e.toRingHom
  let := Module.compHom M (algebraMap R[X] R[X][X])
  let : IsScalarTower R[X] R[X][X] M := .of_algebraMap_smul fun _ _ => rfl
  let : IsScalarTower R R[X] M := .of_algebraMap_smul fun r x => by
    change e (algebraMap R[X] R[X][X] (algebraMap R R[X] r)) • x = r • x
    rw [← IsScalarTower.algebraMap_apply, e.commutes, IsScalarTower.algebraMap_smul]
  have h₀ : HasProjectiveDimensionLE (ModuleCat.of R M) 0 := by
    rw [← projective_iff_hasProjectiveDimensionLE_zero]
    infer_instance
  have h₁ := polynomial_change M h₀
  have h₂ := polynomial_change M h₁
  let f : M ≃ₛₗ[RingHomClass.toRingHom e.toRingEquiv] M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hasProjectiveDimensionLE_of_semiLinearEquiv e.toRingEquiv
    (M:=ModuleCat.of R[X][X] M) f 2

def inclusion (I : Ideal R) : ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ofHom I.subtype) (ofHom I.mkQ)
    (ModuleCat.hom_ext (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero)

lemma inclusion_exact (I : Ideal R) : (inclusion I).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
    I.subtype_injective I.mkQ_surjective

theorem plane_ideal (I : Ideal (plane R)) [Module.Projective R (plane R ⧸ I)] :
    HasProjectiveDimensionLE (ModuleCat.of (plane R) I) 1 :=
  ((inclusion_exact I).hasProjectiveDimensionLT_X₃_iff 1
    (inferInstanceAs (Projective (ModuleCat.of (plane R) (plane R))))).mp
      (plane_dimension (R:=R) (plane R ⧸ I))

end IsoComm.V23.DepthInput
