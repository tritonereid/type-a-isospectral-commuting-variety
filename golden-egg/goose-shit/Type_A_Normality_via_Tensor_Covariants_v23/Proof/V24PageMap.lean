import Proof.V24PageConvergence

/-! # Action of a morphism of exact couples on all pages -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

/-- A morphism of graded exact couples, preserving both indices. -/
structure Hom (C C' : Couple R) where
  D : ∀ p a, C.D p a →ₗ[R] C'.D p a
  E : ∀ p a, C.E p a →ₗ[R] C'.E p a
  i : ∀ p q a, p ≤ q → ∀ x, D p a (C.i p q a x) = C'.i p q a (D q a x)
  j : ∀ p a x, E p a (C.j p a x) = C'.j p a (D p a x)
  k : ∀ p a b, a+1=b → ∀ x, D (p+1) b (C.k p a b x) = C'.k p a b (E p a x)

namespace Hom
variable {C C' : Couple R} (u : C.Hom C') {p q r a b : ℤ} (hr : 1 ≤ r)

include hr in
lemma memZ {x : C.E p a} (hx : x ∈ C.Z r p a) : u.E p a x ∈ C'.Z r p a := by
  obtain ⟨y,hy⟩ := C.memZ.mp hx
  exact C'.memZ.mpr ⟨u.D _ _ y, by rw [← u.i _ _ _ (by omega),hy,u.k _ _ _ rfl]⟩

include hr in
lemma memB {x : C.E p a} (hx : x ∈ C.B r p a) : u.E p a x ∈ C'.B r p a := by
  obtain ⟨y,h,rfl⟩ := C.memB.mp hx
  exact C'.memB.mpr ⟨u.D _ _ y, by rw [← u.i _ _ _ (by omega),h,map_zero], (u.j _ _ _).symm⟩

def cycles (p a : ℤ) : C.Z r p a →ₗ[R] C'.Z r p a :=
  ((u.E p a).comp (C.Z r p a).subtype).codRestrict _ fun z => u.memZ hr z.property

def P (p a : ℤ) : C.P r p a →ₗ[R] C'.P r p a :=
  descend (C.π r p a) ((C'.π r p a).comp (u.cycles hr p a)) (C.π_surj _ _ _)
    fun z h => (C'.π_eq_zero _).mpr (u.memB hr ((C.π_eq_zero z).mp h))

lemma P_π (z : C.Z r p a) :
    u.P hr p a (C.π r p a z) = C'.π r p a (u.cycles hr p a z) := by
  rw [P,descend_apply]
  rfl

lemma P_proj (x : C.D p a) :
    u.P hr p a (C.proj r p a x) = C'.proj r p a (u.D p a x) := by
  rw [proj,LinearMap.comp_apply,u.P_π]
  exact congrArg (C'.π r p a) (Subtype.ext (u.j _ _ _))

lemma first (x : C.P 1 p a) :
    C'.first p a (u.P (r:=1) le_rfl p a x) = u.E p a (C.first p a x) := by
  obtain ⟨z,rfl⟩ := C.π_surj _ _ _ x
  rw [u.P_π, C'.first_apply, C.first_apply]
  rfl

lemma d (hp : p+r=q) (ha : a+1=b) (x : C.P r p a) :
    u.P hr q b (C.d hp ha x) = C'.d hp ha (u.P hr p a x) := by
  obtain ⟨z,rfl⟩ := C.π_surj _ _ _ x
  obtain ⟨y,hy⟩ := C.exists_lift hp ha z
  rw [C.d_apply hp ha z hy,u.P_proj,u.P_π]
  exact (C'.d_apply hp ha _ (y:=u.D q b y)
    (by rw [← u.i _ _ _ (by omega),hy,u.k _ _ _ ha]; rfl)).symm

def page : C.page r ⟶ C'.page r where
  f x := ModuleCat.ofHom (u.P hr x.1 (total x))
  comm' x y h := by
    rw [C.page_d h,C'.page_d h]
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (u.d hr (column h) (degree h) z).symm)

end Hom

end Couple
end IsoComm.V23.Page
