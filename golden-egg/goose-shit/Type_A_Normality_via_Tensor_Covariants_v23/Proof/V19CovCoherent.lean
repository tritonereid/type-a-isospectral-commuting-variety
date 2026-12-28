import Proof.V19DepthImageH
import Proof.V19CxFinite
import Proof.V19Charts

/-!
# Boundedness and coherence after derived comparison

On the affine noetherian parameter space coherence is finite
presentation of cohomology in each degree. This applies to an
arbitrary isomorphic object of the derived category.
-/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory Cx Hilb
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A]

theorem finite_transfer {K L : Complex A} (e : image K ≅ image L) (i : ℕ)
    (h : Module.Finite A (H K i)) : Module.Finite A (H L i) :=
  Module.Finite.equiv ((homologyFunctor (ModuleCat.{0} A) (i : ℤ)).mapIso e).toLinearEquiv

def BoundedCoherent (X : D A) (d : ℕ) : Prop :=
  X.IsGE 0 ∧ X.IsLE (d : ℤ) ∧
    ∀ i : ℤ, Module.FinitePresentation A ((homologyFunctor (ModuleCat.{0} A) i).obj X)

theorem BoundedCoherent.transfer {X Y : D A} {d : ℕ} (h : BoundedCoherent X d)
    (e : X ≅ Y) : BoundedCoherent Y d := by
  refine ⟨(isGE_iff _ _).mpr fun i hi =>
    ((isGE_iff _ _).mp h.1 i hi).of_iso ((homologyFunctor (ModuleCat.{0} A) i).mapIso e.symm),
    (isLE_iff _ _).mpr fun i hi =>
    ((isLE_iff _ _).mp h.2.1 i hi).of_iso ((homologyFunctor (ModuleCat.{0} A) i).mapIso e.symm),?_⟩
  intro i
  have := h.2.2 i
  exact Module.FinitePresentation.of_equiv ((homologyFunctor (ModuleCat.{0} A) i).mapIso e).toLinearEquiv

variable [IsNoetherianRing A]

theorem finite_H (K : Complex A) (i : ℕ) (h : Module.Finite A (K.X i)) :
    Module.Finite A (H K i) := by
  have : Module.Finite A (K.cycles i) := Module.Finite.of_injective (K.iCycles i).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have : Module.Finite A (K.homology i) := Module.Finite.of_surjective (K.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact Module.Finite.equiv (homologyIso K i).symm.toLinearEquiv

theorem coherent_image (K : Complex A) (d : ℕ) (h : ∀ i, Module.Finite A (H K i))
    (he : ∀ i : ℕ, d < i → IsZero (K.X i)) : BoundedCoherent (image K) d := by
  refine ⟨ge_image K,le_image K d he,fun i => ?_⟩
  have : Module.Finite A ((homologyFunctor (ModuleCat.{0} A) i).obj (image K)) := by
    rcases lt_or_ge i 0 with hi|hi
    · have := ModuleCat.isZero_iff_subsingleton.mp (isZero_of_isGE (image K) 0 i hi)
      infer_instance
    · rw [← Int.toNat_of_nonneg hi]
      exact h i.toNat
  exact Module.finitePresentation_of_finite _ _

omit [IsNoetherianRing A] in
lemma cube_bounded {m : ℕ} (X : Cube A m) (i : ℕ) (hi : m < i) :
    IsZero (X.complex.X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (X.Term i)
  have : IsEmpty (Cell m i) := ⟨fun D => by
    have h := Finset.card_le_univ D.val
    rw [Fintype.card_fin,D.property] at h
    omega⟩
  infer_instance

theorem cov_finite (n m i : ℕ) : Module.Finite (R n m) (H (covCube n m).complex i) :=
  finite_H _ _ (finite_term n m i)

theorem poly_finite (n m i : ℕ) : Module.Finite (R n m) (H (polyCube n m).complex i) := by
  apply finite_H
  change Module.Finite (R n m) ((E : Cell m i) → PolyFace n E.val)
  infer_instance

theorem cov_coherent (n m : ℕ) : BoundedCoherent (image (covCube n m).complex) m :=
  coherent_image _ _ (cov_finite n m) (cube_bounded _)

theorem poly_coherent (n m : ℕ) : BoundedCoherent (image (polyCube n m).complex) m :=
  coherent_image _ _ (poly_finite n m) (cube_bounded _)

end IsoComm.V19.Hyper
