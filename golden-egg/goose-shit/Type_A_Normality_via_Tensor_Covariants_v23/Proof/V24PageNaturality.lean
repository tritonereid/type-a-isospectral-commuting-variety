import Proof.V24PageMap

/-! # Naturality of the spectral sequence and the limiting filtration -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple.Hom

variable {C C' : Couple R} (u : C.Hom C')

variable {r : ℤ} (hr : 1 ≤ r) (x : ℤ × ℤ)

lemma hmap (z : C.Z (r+1) x.1 (total x)) :
    HomologicalComplex.homologyMap (u.page hr) x (C.classOf hr x z) =
      C'.classOf hr x (u.cycles (r:=r+1) (by omega) _ _ z) := by
  apply homologyClass_nat _ ((HomologicalComplex.shortComplexFunctor _ _ x).map (u.page hr))
  exact u.P_π hr ⟨z.val,C.Z_anti hr (by omega) _ _ z.property⟩

lemma step : HomologicalComplex.homologyMap (u.page hr) x ≫ (C'.step hr x).hom =
    (C.step hr x).hom ≫ (u.page (r:=r+1) (by omega)).f x := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := C.classOf_surj hr x v
  change (C'.step hr x).hom (HomologicalComplex.homologyMap (u.page hr) x (C.classOf hr x z)) =
    u.P (r:=r+1) (by omega) x.1 (total x) ((C.step hr x).hom (C.classOf hr x z))
  rw [u.hmap,C'.step_apply,C.step_apply,u.P_π]

/-- The induced morphism in the category of spectral sequences. -/
def spectral : C.spectral ⟶ C'.spectral where
  hom _ h := u.page h
  comm r r' x h hr := by
    subst r'
    exact u.step hr x

lemma memF {p a : ℤ} {x : C.D 0 a} (hx : x ∈ C.F p a) : u.D 0 a x ∈ C'.F p a := by
  by_cases hp : 0 ≤ p
  · rw [C.F_of_nonneg hp] at hx
    rw [C'.F_of_nonneg hp]
    obtain ⟨y,rfl⟩ := hx
    exact ⟨_,(u.i _ _ _ hp y).symm⟩
  · rw [C'.full (p:=p) (by omega)]
    exact Submodule.mem_top

def F (p a : ℤ) : C.F p a →ₗ[R] C'.F p a :=
  ((u.D 0 a).comp (C.F p a).subtype).codRestrict _ fun z => u.memF z.property

def gr (p a : ℤ) : C.gr p a →ₗ[R] C'.gr p a :=
  descend (C.grπ p a) ((C'.grπ p a).comp (u.F p a))
    ((C.F (p+1) a).comap (C.F p a).subtype).mkQ_surjective
    fun z h => (C'.gr_zero _).mpr (u.memF ((C.gr_zero z).mp h))

lemma gr_apply {p a : ℤ} (hp : 0 ≤ p) (x : C.D p a) :
    u.gr p a (C.graded hp x) = C'.graded hp (u.D p a x) := by
  rw [graded,LinearMap.comp_apply,gr,descend_apply]
  exact congrArg (C'.grπ p a) (Subtype.ext (u.i _ _ _ hp x))

lemma limit {m p a : ℤ} (h : C.Bounded m) (h' : C'.Bounded m) (hp : 0 ≤ p)
    (hm : m < r) (hs : p < r) (x : C.P r p a) :
    u.gr p a (C.limit h hp hm hs a x) = C'.limit h' hp hm hs a (u.P hr p a x) := by
  obtain ⟨z,rfl⟩ := C.proj_surj h (by omega) a x
  rw [C.limit_apply,u.P_proj,C'.limit_apply,u.gr_apply]

end Couple.Hom
end IsoComm.V23.Page
