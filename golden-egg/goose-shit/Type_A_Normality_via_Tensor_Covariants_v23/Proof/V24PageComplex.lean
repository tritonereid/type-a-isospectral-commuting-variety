import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Proof.V24PageCycles

/-! # The page as a homological complex of modules -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

abbrev shape (r : ℤ) := ComplexShape.up' ((r,1-r) : ℤ × ℤ)

abbrev total (x : ℤ × ℤ) := x.1 + x.2

variable {r : ℤ} {x y : ℤ × ℤ}

lemma column (h : (shape r).Rel x y) : x.1+r = y.1 :=
  congrArg Prod.fst (show x + (r,1-r) = y from h)

lemma degree (h : (shape r).Rel x y) : total x + 1 = total y := by
  change x + (r,1-r) = y at h
  subst y
  simp only [total,Prod.fst_add,Prod.snd_add]
  omega

lemma prev_rel (r : ℤ) (x : ℤ × ℤ) : (shape r).Rel ((shape r).prev x) x := by
  have h : (shape r).Rel (x - (r,1-r)) x := sub_add_cancel _ _
  rw [(shape r).prev_eq' h]
  exact h

lemma next_rel (r : ℤ) (x : ℤ × ℤ) : (shape r).Rel x ((shape r).next x) := by
  have h : (shape r).Rel x (x + (r,1-r)) := rfl
  rw [(shape r).next_eq' h]
  exact h

abbrev entry (r : ℤ) (x : ℤ × ℤ) :=
  ModuleCat.of R (C.P r x.1 (total x))

/-- Every arrow has bidegree `(r,1-r)`. -/
def page (r : ℤ) : HomologicalComplex (ModuleCat.{0} R) (shape r) where
  X := C.entry r
  d x y := if h : (shape r).Rel x y then ModuleCat.ofHom (C.d (column h) (degree h)) else 0
  shape x y h := dite_eq_right h
  d_comp_d' x y z h h' := by
    rw [dite_eq_left h, dite_eq_left h']
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun u => C.d_comp_d (column h) (degree h) (column h') (degree h') u

lemma page_d (h : (shape r).Rel x y) :
    (C.page r).d x y = ModuleCat.ofHom (C.d (column h) (degree h)) :=
  dite_eq_left h

lemma cycle_iff (hr : 1 ≤ r) (x : ℤ × ℤ) (z : C.Z r x.1 (total x)) :
    ((C.page r).sc x).g.hom (C.π r x.1 (total x) z) = 0 ↔
      z.val ∈ C.Z (r+1) x.1 (total x) := by
  change ((C.page r).d x ((shape r).next x)).hom _ = 0 ↔ _
  rw [C.page_d (next_rel r x)]
  exact C.d_zero_iff hr _ _ _

lemma boundary_iff (hr : 1 ≤ r) (x : ℤ × ℤ) (z : C.Z r x.1 (total x)) :
    C.π r x.1 (total x) z ∈ ((C.page r).sc x).f.hom.range ↔
      z.val ∈ C.B (r+1) x.1 (total x) := by
  change _ ∈ ((C.page r).d ((shape r).prev x) x).hom.range ↔ _
  rw [C.page_d (prev_rel r x)]
  exact C.mem_range_d hr _ _ _

end Couple
end IsoComm.V23.Page
