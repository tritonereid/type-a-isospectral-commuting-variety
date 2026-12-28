import Proof.V19CovPuncMain

/-!
# Weighted cycles for the global Hilbert–Chow morphism

For every geometric point of the represented Hilbert functor, the
Hilbert–Chow image is the orbit of a tuple. Each such tuple enumerates
the whole support with the multiplicities of its local rings.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open CategoryTheory AlgebraicGeometry
open Hilb.Frame Punctual
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k : Type} [Field k] [Algebra ℂ k] [IsAlgClosed k]
    (F : Global.Points n m k) (u : R n m →ₐ[ℂ] k)

def image (F : Global.Points n m k) (u : R n m →ₐ[ℂ] k) : Prop :=
  F.val ≫ Glued.hilbertChow n m = Global.contramap u ≫ Glued.quotient n m

omit [IsAlgClosed k] in
lemma image_iff : image F u ↔ ∀ r : Symmetric.B n m, Punctual.cycle F r = u r.val := by
  rw [image,← Punctual.cycle_eq,Global.contramap,Glued.quotient,← Spec.map_comp]
  exact ⟨fun h x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Spec.map_injective h)) x,fun h => congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))⟩

theorem image_exists : ∃ u : R n m →ₐ[ℂ] k, image F u := by
  obtain ⟨S,a,f,rfl⟩ := field_chart F
  obtain ⟨u,hu⟩ := exists_representative (Global.has a) f
  refine ⟨u,?_⟩
  rw [image_iff,cycle_chart]
  exact hu

abbrev coordinateRing (F : Global.Points n m k) :=
  Plane k ⧸ (Global.classify n m k F).val.I

theorem weighted_image (h : image F u) :
    ∃ e : Fin m → coordinateRing F →ₐ[k] k,
      (∀ i p, e i (Ideal.Quotient.mk _ p) = MvPolynomial.aeval (tuple u i) p) ∧
      Function.Surjective (fun i => point (e i)) ∧
      ∀ p : PrimeSpectrum (coordinateRing F), Module.length (loc p) (loc p) =
        ((Finset.univ.filter fun i => point (e i) = p).card : ℕ∞) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  obtain ⟨S,a,f,rfl⟩ := field_chart F
  rw [image_iff,cycle_chart] at h
  unfold coordinateRing
  rw [Global.classify_chart]
  exact weighted_cycle a f u h

end IsoComm.V19.Hilb.Cycle
