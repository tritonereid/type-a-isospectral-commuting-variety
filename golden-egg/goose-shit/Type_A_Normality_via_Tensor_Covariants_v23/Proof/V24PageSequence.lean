import Proof.V24PageRepresentatives
import Proof.V24PageComplex

/-! # Identifying the next page with homology -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {r : ℤ} (hr : 1 ≤ r) (x : ℤ × ℤ)

def rep : C.Z (r+1) x.1 (total x) →ₗ[R] ((C.page r).sc x).g.hom.ker :=
  ((C.π r x.1 (total x)).comp (Submodule.inclusion (C.Z_anti hr (by omega) _ _))).codRestrict _
    fun z => (C.cycle_iff hr x _).mpr z.property

lemma rep_surj : Function.Surjective (C.rep hr x) := by
  rintro ⟨z,hz⟩
  obtain ⟨u,rfl⟩ := C.π_surj r x.1 (total x) z
  exact ⟨⟨u.val,(C.cycle_iff hr x u).mp hz⟩,Subtype.ext rfl⟩

def classOf : C.Z (r+1) x.1 (total x) →ₗ[R] (C.page r).homology x :=
  (homologyClass ((C.page r).sc x)).comp (C.rep hr x)

lemma classOf_surj : Function.Surjective (C.classOf hr x) :=
  (homologyClass_surj _).comp (C.rep_surj hr x)

lemma classOf_zero (z : C.Z (r+1) x.1 (total x)) :
    C.classOf hr x z = 0 ↔ C.π (r+1) x.1 (total x) z = 0 := by
  rw [classOf,LinearMap.comp_apply,homologyClass_zero,C.π_eq_zero]
  exact C.boundary_iff hr x ⟨z.val,C.Z_anti hr (by omega) _ _ z.property⟩

def step : (C.page r).homology x ≅ (C.page (r+1)).X x :=
  (quotientEquiv (C.classOf hr x) (C.π (r+1) x.1 (total x)) (C.classOf_surj hr x)
    (C.π_surj _ _ _) (C.classOf_zero hr x)).toModuleIso

lemma step_apply (z : C.Z (r+1) x.1 (total x)) :
    (C.step hr x).hom (C.classOf hr x z) = C.π (r+1) x.1 (total x) z :=
  quotientEquiv_apply (C.classOf hr x) (C.π _ _ _) (C.classOf_surj hr x) (C.π_surj _ _ _)
    (C.classOf_zero hr x) z

/-- The cohomological spectral sequence, starting with page one, as a
mathlib spectral sequence with its homology isomorphisms in all degrees. -/
def spectral : CohomologicalSpectralSequence (ModuleCat.{0} R) 1 where
  page r _ := C.page r
  iso r r' x h hr := by
    subst r'
    exact C.step hr x

end Couple
end IsoComm.V23.Page
