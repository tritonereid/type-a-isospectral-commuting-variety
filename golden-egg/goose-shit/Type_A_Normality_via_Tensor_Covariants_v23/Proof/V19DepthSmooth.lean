import Proof.V19DepthSmoothKernel
import Proof.V19DepthSmoothNak
import Proof.V19DepthSmoothLocal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Smoothness of the invariant Hilbert charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

open Algebra
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k A] [Module.Projective A Ω[A⁄k]]

theorem extension (P : Algebra.Extension k A) [IsNoetherianRing P.Ring]
    [Algebra.FormallySmooth k P.Ring] [Module.Free P.Ring Ω[P.Ring⁄k]] :
    Algebra.FormallySmooth k A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite P.Ring P.Cotangent :=
    Module.Finite.of_surjective _ Extension.Cotangent.mk_surjective
  have : Module.Finite A P.Cotangent := .of_restrictScalars_finite P.Ring _ _
  apply (P.formallySmooth_iff_split_injection).mpr
  apply split _ P.toKaehler P.toKaehler_surjective P.exact_cotangentComplex_toKaehler
  intro p hp x hx
  obtain ⟨f,rfl⟩ := closed_point k p
  exact cotangent_at P f x hx

theorem of_projective (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k A]
    [Module.Projective A Ω[A⁄k]] : Algebra.Smooth k A := by
  obtain ⟨n,⟨P⟩⟩ := Algebra.FiniteType.iff_exists_generators.mp
    (inferInstance : Algebra.FiniteType k A)
  have : IsNoetherianRing P.toExtension.Ring :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) k))
  have : Algebra.FormallySmooth k P.toExtension.Ring :=
    inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin n) k))
  have : Module.Free P.toExtension.Ring Ω[P.toExtension.Ring⁄k] :=
    inferInstanceAs (Module.Free (MvPolynomial (Fin n) k) Ω[MvPolynomial (Fin n) k⁄k])
  exact ⟨extension P.toExtension,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end IsoComm.V19.Hilb.Smooth

namespace IsoComm.V19.Hilb
open Smooth

/-- The invariant charts, including arbitrary finite nonempty intersections,
are smooth over the complex numbers. -/
theorem smooth_base {n m : ℕ} (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Algebra.Smooth ℂ (base n m S) := by
  let a : ↥S := ⟨hS.choose,hS.choose_spec⟩
  have := Smooth.finite_type a
  have := chart_projective a
  exact Smooth.of_projective ℂ (A S)

end IsoComm.V19.Hilb
