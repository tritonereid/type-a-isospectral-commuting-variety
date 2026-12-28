import Proof.V19CovQuotMain
import Proof.V19DepthFamFiber

/-!
# Local lengths on the actual universal family
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame Global.Universal
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

lemma equiv_length {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  rw [Module.length_eq_height,Module.length_eq_height]
  have h := Order.height_orderIso e.idealComapOrderIso ⊤
  rw [OrderIso.map_top] at h
  exact h

lemma length_iso {X Y : Scheme.{0}} (e : X ≅ Y) (p : X) :
    Module.length (Y.presheaf.stalk (e.hom p)) (Y.presheaf.stalk (e.hom p)) =
      Module.length (X.presheaf.stalk p) (X.presheaf.stalk p) :=
  equiv_length (asIso (e.hom.stalkMap p)).commRingCatIsoToRingEquiv

variable {m : ℕ} {k : Type} [Field k] [Algebra ℂ k] (F : Global.Points 0 m k)

abbrev familyFiber (F : Global.Points 0 m k) := pullback F.val (projection m)

def familyIso : Spec (.of (Q (ideal F))) ≅ familyFiber F :=
  (cartesian F).isoPullback

abbrev stalk (x : familyFiber F) := (familyFiber F).presheaf.stalk x

lemma fiber_length (p : PrimeSpectrum (Q (ideal F))) :
    Module.length (stalk F ((familyIso F).hom p)) (stalk F ((familyIso F).hom p)) =
      Module.length (loc p) (loc p) :=
  (length_iso (familyIso F) p).trans (equiv_length
    (Spec.stalkIso (.of (Q (ideal F))) p).commRingCatIsoToRingEquiv)

def embedPoint (a : Q (ideal F) →ₐ[k] k) : Global.aff k ⟶ familyFiber F :=
  Spec.map (CommRingCat.ofHom a.toRingHom) ≫ (familyIso F).hom

lemma embedding (a : Q (ideal F) →ₐ[k] k) :
    embedPoint F a ≫ pullback.fst _ _ = 𝟙 _ := by
  rw [embedPoint,Category.assoc,familyIso,IsPullback.isoPullback_hom_fst,
    Global.contramap,← Spec.map_comp,← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x => a.commutes x)))

lemma embedded_point (a : Q (ideal F) →ₐ[k] k) (t : PrimeSpectrum k) :
    embedPoint F a t = (familyIso F).hom (point a) := by
  rw [show t = (⟨⊥,inferInstance⟩ : PrimeSpectrum k) from Subsingleton.elim _ _]
  rfl

def location (p : Fin 2 → k) : Global.Coord 1 →ₐ[ℂ] k :=
  MvPolynomial.aeval (Sum.elim (fun _ => p 0) (fun _ => p 1))

lemma coordinates (a : Q (ideal F) →ₐ[k] k) (p : Fin 2 → k)
    (h : ∀ x, a (Ideal.Quotient.mk _ x) = MvPolynomial.aeval p x) :
    embedPoint F a ≫ pullback.snd _ _ ≫ into m ≫ Global.mark 1 m =
      Global.contramap (location p) := by
  rw [embedPoint,Category.assoc,familyIso,IsPullback.isoPullback_hom_snd_assoc,
    toUniversal_into_assoc,Global.mark_coordinates,generic_value]
  change Global.contramap (a.restrictScalars ℂ) ≫ Global.contramap _ = _
  rw [← Global.contra_comp]
  apply congrArg Global.contramap
  apply MvPolynomial.algHom_ext
  rintro (i|i)
  · rw [AlgHom.comp_apply,Global.coordinates,location,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact (h (MvPolynomial.X 0)).trans (MvPolynomial.aeval_X p 0)
  · rw [AlgHom.comp_apply,Global.coordinates,location,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact (h (MvPolynomial.X 1)).trans (MvPolynomial.aeval_X p 1)

end IsoComm.V19.Hilb.Cycle
