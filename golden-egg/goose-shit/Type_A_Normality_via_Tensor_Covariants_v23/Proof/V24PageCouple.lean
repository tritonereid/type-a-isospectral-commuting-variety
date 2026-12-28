import Proof.V24PageQuot

/-! # Exact couples, cycles and boundaries with integer filtration and total degrees -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

/-- The first index is the column and the second is the total cohomological
degree. Only the maps `i p q a` for `p ≤ q` and `k p a b` for `a+1=b` are used. -/
structure Couple (R : Type) [CommRing R] where
  D : ℤ → ℤ → ModuleCat.{0} R
  E : ℤ → ℤ → ModuleCat.{0} R
  i : ∀ p q a, D q a →ₗ[R] D p a
  j : ∀ p a, D p a →ₗ[R] E p a
  k : ∀ p a b, E p a →ₗ[R] D (p+1) b
  i_id : ∀ p a (x : D p a), i p p a x = x
  i_comp : ∀ p q t a, p ≤ q → q ≤ t → ∀ x, i p q a (i q t a x) = i p t a x
  ij : ∀ p a, Function.Exact (i p (p+1) a) (j p a)
  jk : ∀ p a b, a+1 = b → Function.Exact (j p a) (k p a b)
  ki : ∀ p a b, a+1 = b → Function.Exact (k p a b) (i p (p+1) b)

namespace Couple

variable (C : Couple R)

/-- Elements surviving all outgoing differentials before page `r`. -/
def Z (r p a : ℤ) : Submodule R (C.E p a) :=
  (C.i (p+1) (p+r) (a+1)).range.comap (C.k p a (a+1))

/-- Images of all incoming differentials before page `r`. -/
def B (r p a : ℤ) : Submodule R (C.E p a) :=
  (C.i (p+1-r) p a).ker.map (C.j p a)

lemma memZ {r p a : ℤ} {x : C.E p a} :
    x ∈ C.Z r p a ↔ ∃ y, C.i (p+1) (p+r) (a+1) y = C.k p a (a+1) x :=
  Iff.rfl

lemma memB {r p a : ℤ} {x : C.E p a} :
    x ∈ C.B r p a ↔ ∃ y, C.i (p+1-r) p a y = 0 ∧ C.j p a y = x :=
  Iff.rfl

lemma j_memZ (r p a : ℤ) (x : C.D p a) : C.j p a x ∈ C.Z r p a := by
  exact ⟨0, (map_zero _).trans ((C.jk p a _ rfl).apply_apply_eq_zero x).symm⟩

lemma B_le_Z (r s p a : ℤ) : C.B r p a ≤ C.Z s p a := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := C.memB.mp hx
  exact C.j_memZ _ _ _ _

lemma Z_anti {r s : ℤ} (hr : 1 ≤ r) (hs : r ≤ s) (p a : ℤ) : C.Z s p a ≤ C.Z r p a := by
  intro x hx
  obtain ⟨y,hy⟩ := C.memZ.mp hx
  exact ⟨C.i (p+r) (p+s) (a+1) y, (C.i_comp _ _ _ _ (by omega) (by omega) _).trans hy⟩

lemma B_mono {r s : ℤ} (hr : 1 ≤ r) (hs : r ≤ s) (p a : ℤ) : C.B r p a ≤ C.B s p a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := C.memB.mp hx
  refine C.memB.mpr ⟨y,?_,rfl⟩
  rw [← C.i_comp _ (p+1-r) _ _ (by omega) (by omega), hy, map_zero]

abbrev boundaries (r p a : ℤ) := (C.B r p a).comap (C.Z r p a).subtype

/-- Entry `Eᵣ^{p,a-p}` of the spectral sequence. -/
abbrev P (r p a : ℤ) := C.Z r p a ⧸ C.boundaries r p a

abbrev π (r p a : ℤ) : C.Z r p a →ₗ[R] C.P r p a := (C.boundaries r p a).mkQ

lemma π_surj (r p a : ℤ) : Function.Surjective (C.π r p a) :=
  (C.boundaries r p a).mkQ_surjective

lemma π_eq_zero {r p a : ℤ} (x : C.Z r p a) :
    C.π r p a x = 0 ↔ x.val ∈ C.B r p a :=
  Submodule.Quotient.mk_eq_zero (C.boundaries r p a)

lemma π_eq {r p a : ℤ} (x y : C.Z r p a) :
    C.π r p a x = C.π r p a y ↔ x.val - y.val ∈ C.B r p a :=
  Submodule.Quotient.eq (C.boundaries r p a)

def proj (r p a : ℤ) : C.D p a →ₗ[R] C.P r p a :=
  (C.π r p a).comp ((C.j p a).codRestrict _ (C.j_memZ r p a))

lemma proj_eq_zero {r p a : ℤ} (x : C.D p a) :
    C.proj r p a x = 0 ↔ C.j p a x ∈ C.B r p a :=
  C.π_eq_zero ⟨_, C.j_memZ r p a x⟩

end Couple
end IsoComm.V23.Page
