import Proof.V23McKayPolynomial
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A projective dimension bound for all modules on affine space

Using the preceding presentation adds at most one to projective dimension
at each polynomial extension. The induction uses arbitrary modules so
restriction to the smaller polynomial ring does not need to preserve
finite generation.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits Polynomial ModuleCat
open scoped TensorProduct
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 66000

def DimensionLE (A : Type) [Ring A] (d : ℕ) : Prop :=
  ∀ M : ModuleCat.{0} A, HasProjectiveDimensionLE M d

variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

lemma dimension_map (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesProjectiveObjects] (M : ModuleCat.{0} R)
    (h : HasProjectiveDimensionLE M d) : HasProjectiveDimensionLE (F.obj M) d := by
  induction d generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    exact F.projective_obj_of_projective h
  | succ n ih =>
    let T := M.projectiveShortComplex
    have hs := M.shortExact_projectiveShortComplex
    have hm := (hs.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp h
    exact ((hs.map_of_exact F).hasProjectiveDimensionLT_X₃_iff n
      (F.projective_obj_of_projective (inferInstanceAs (Projective T.X₂)))).mpr (ih _ hm)

attribute [local instance] RingHomInvPair.of_ringEquiv in
lemma DimensionLE.of_equiv (h : DimensionLE R d) (e : R ≃+* S) : DimensionLE S d := by
  intro M
  let N := (restrictScalars e.toRingHom).obj M
  let f : N ≃ₛₗ[RingHomClass.toRingHom e] M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := h N
  exact hasProjectiveDimensionLE_of_semiLinearEquiv e (M:=N) f d

lemma DimensionLE.baseChange (h : DimensionLE R d) [Algebra R S] [Module.Flat R S]
    (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) d := by
  have hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have := Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (extendRestrictScalarsAdj.{0,0,0} (algebraMap R S))
  let P (a : Algebra R S) : Prop := HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) d
  have hp : P (algebraMap R S).toAlgebra :=
    dimension_map (extendScalars (algebraMap R S)) M (h M)
  rw [toAlgebra_algebraMap] at hp
  exact hp

open PolynomialStep in
lemma DimensionLE.polynomial (h : DimensionLE R d) : DimensionLE R[X] (d+1) := by
  intro M
  let := Module.compHom M (algebraMap R R[X])
  let : IsScalarTower R R[X] M := .of_algebraMap_smul fun _ _ => rfl
  let N := ModuleCat.of R[X] (PolynomialModule R M)
  let f : N ⟶ N := ModuleCat.ofHom (difference R M)
  let g : N ⟶ M := ModuleCat.ofHom (evaluate R M)
  let T := ShortComplex.mk f g (ModuleCat.hom_ext (LinearMap.ext (zero (R:=R))))
  have hs : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (PolynomialStep.exact (R:=R) (M:=M)) inj onto
  have ht := h.baseChange (S:=R[X]) (ModuleCat.of R M)
  have hn : HasProjectiveDimensionLE N d :=
    hasProjectiveDimensionLE_of_linearEquiv
      (M:=ModuleCat.of R[X] (R[X] ⊗[R] M))
      (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M) d
  exact hs.hasProjectiveDimensionLT_X₃ (d+1) hn
    (hasProjectiveDimensionLT_of_ge N (d+1) (d+2) (by omega))

variable (k : Type) [Field k]

theorem affine_dimension (σ : Type) [Finite σ] :
    DimensionLE (MvPolynomial σ k) (Nat.card σ) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h =>
    rw [← Nat.card_congr e]
    exact h.of_equiv (MvPolynomial.renameEquiv _ e).toRingEquiv
  | h_empty =>
    rw [Nat.card_of_isEmpty]
    have hk : DimensionLE k 0 := fun _ => by
      rw [← projective_iff_hasProjectiveDimensionLE_zero]
      infer_instance
    exact hk.of_equiv (MvPolynomial.isEmptyRingEquiv k _).symm
  | h_option h =>
    rw [Finite.card_option]
    exact h.polynomial.of_equiv (MvPolynomial.optionEquivLeft _ _).toRingEquiv.symm

end IsoComm.V23.McKay
