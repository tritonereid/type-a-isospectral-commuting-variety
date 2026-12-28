import Proof.V24DepthInputLocal
import Proof.V19CovSmooth
import Proof.V19CovFiber
import Proof.V19DepthFamIncidence

/-!
# The universal family and the ideals on the Hilbert charts

Both the incidence ideal on the Hilbert scheme times a product of planes
and its pullback to the ordered scheme have pure codimension two.
Their stalks have projective dimension one on their respective supports.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma noetherian_base (hS : S.Nonempty) : IsNoetherianRing (A S) := by
  have := Smooth.finite_type (⟨_,hS.choose_spec⟩ : ↥S)
  exact Algebra.FiniteType.isNoetherianRing ℂ (A S)

lemma noetherian_ordered (S : Finset (Fin (count n m))) : IsNoetherianRing (U S) := by
  have := Fiber.chart_finite S
  exact Algebra.FiniteType.isNoetherianRing (R n m) (U S)

lemma family_free (a : ↥S) :
    Module.Finite (A S) (Plane (A S) ⧸ family a) ∧
      Module.Free (A S) (Plane (A S) ⧸ family a) :=
  ⟨Module.Finite.equiv (family_basis a a).basisEquiv,
    Module.Free.of_equiv (family_basis a a).basisEquiv⟩

theorem family_ideal (a : ↥S) : PlaneIdeal (family a) := by
  have := noetherian_base (S:=S) ⟨_,a.property⟩
  obtain ⟨_,_⟩ := family_free a
  exact of_finite_projective (R:=A S) (family a)

theorem base_ideal (hS : S.Nonempty) (i : Fin n) :
    PlaneIdeal (External.baseUniversal S i) := by
  let a : ↥S := ⟨_,hS.choose_spec⟩
  let := prAlg a i
  have := noetherian_base hS
  have := noetherian_base (S:=bare S) ⟨_,(erasePoints a).property⟩
  have : Module.Flat (Unmarked S) (A S) := projection_flat a i
  rw [← project_family a i]
  exact (family_ideal (erasePoints a)).pull (S:=A S)

theorem ordered_ideal (hS : S.Nonempty) (i : Fin n) : PlaneIdeal (universal S i) := by
  have := noetherian_base hS
  have := noetherian_ordered S
  have := Procesi.flat hS
  rw [← External.pull_universal hS]
  exact (base_ideal hS i).pull

/-- The universal family on the unmarked determinant chart times the plane. -/
theorem family_local (a : ↥S) (P : Ideal (Plane (A S))) [P.IsPrime] (h : family a ≤ P) :
    (atPoint P (family a)).height = 2 ∧
      projectiveDimension (ModuleCat.of (Localization.AtPrime P) (atPoint P (family a))) = 1 := by
  have := noetherian_base (S:=S) ⟨_,a.property⟩
  exact (family_ideal a).at_prime P h

theorem base_local (hS : S.Nonempty) (i : Fin n) (P : Ideal (A S)) [P.IsPrime]
    (h : External.baseUniversal S i ≤ P) :
    (atPoint P (External.baseUniversal S i)).height = 2 ∧
      projectiveDimension (ModuleCat.of (Localization.AtPrime P)
        (atPoint P (External.baseUniversal S i))) = 1 := by
  have := noetherian_base hS
  exact (base_ideal hS i).at_prime P h

theorem ordered_local (hS : S.Nonempty) (i : Fin n) (P : Ideal (U S)) [P.IsPrime]
    (h : universal S i ≤ P) :
    (atPoint P (universal S i)).height = 2 ∧
      projectiveDimension (ModuleCat.of (Localization.AtPrime P)
        (atPoint P (universal S i))) = 1 := by
  have := noetherian_ordered S
  exact (ordered_ideal hS i).at_prime P h

open Frame.Global
variable {D : Finset (Fin (count 1 m))}

/-- The ideal of the universal subscheme, evaluated on each of the actual
affine charts of the product with one marked plane. -/
theorem universal_local (hD : D.Nonempty) (P : Ideal (A D)) [P.IsPrime] :
    let I := (incidence m (0 : Fin 1)).atTest (.of (A D)) (Glued.baseMap D hD)
    I ≤ P → (atPoint P I).height = 2 ∧
      projectiveDimension (ModuleCat.of (Localization.AtPrime P) (atPoint P I)) = 1 := by
  rw [incidence_chart]
  exact base_local hD 0 P

end IsoComm.V23.DepthInput
