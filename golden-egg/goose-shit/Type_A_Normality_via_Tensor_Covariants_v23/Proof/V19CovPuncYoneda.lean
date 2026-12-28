import Proof.V19CovPuncGlue

/-!
# From natural bijections on reduced affine tests to isomorphisms
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {k T B ι : Type} [Field k] [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]
    {X Y : OverK k}

structure NaturalEquiv (X Y : OverK k) where
  app (T : Type) [CommRing T] [Algebra k T] [_root_.IsReduced T] : Test X T ≃ Test Y T
  natural {T B : Type} [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]
    [_root_.IsReduced T] [_root_.IsReduced B] (p : Test X T) (f : T →ₐ[k] B) :
    app B (restrict p f) = restrict (app T p) f

namespace NaturalEquiv

variable (e : NaturalEquiv X Y)

def forth : Change X Y where
  app T := e.app T
  natural := e.natural

def back : Change Y X where
  app T := (e.app T).symm
  natural p f := by
    apply (e.app _).injective
    rw [Equiv.apply_symm_apply,e.natural,Equiv.apply_symm_apply]

def iso [AlgebraicGeometry.IsReduced X.left] [AlgebraicGeometry.IsReduced Y.left] :
    X ≅ Y where
  hom := e.forth.morphism
  inv := e.back.morphism
  hom_inv_id := e.forth.comp_id e.back (fun T _ _ _ p => (e.app T).symm_apply_apply p)
  inv_hom_id := e.back.comp_id e.forth (fun T _ _ _ p => (e.app T).apply_symm_apply p)

end NaturalEquiv

variable [Fintype ι] (W : ι → OverK k)

def asArrow {X : OverK k} (p : Test X T) : Over.mk (structureK k T) ⟶ X :=
  Over.homMk p.val p.property

def projection (g : Test (∏ᶜ W) T) (i : ι) : Test (W i) T :=
  ⟨g.val ≫ (Pi.π W i).left,by rw [Category.assoc,Over.w,g.property]⟩

def gather (p : ∀ i, Test (W i) T) : Test (∏ᶜ W) T :=
  ⟨(Pi.lift (fun i => asArrow (p i))).left,Over.w _⟩

lemma projection_gather (p : ∀ i, Test (W i) T) (i : ι) :
    projection W (gather W p) i = p i := by
  apply Subtype.ext
  exact congrArg Over.Hom.left (Pi.lift_comp_π (fun i => asArrow (p i)) i)

lemma gather_projection (p : Test (∏ᶜ W) T) : gather W (projection W p) = p := by
  have e : Pi.lift (fun i => asArrow (projection W p i)) = asArrow p := by
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π]
    rfl
  exact Subtype.ext (congrArg Over.Hom.left e)

def productTests (T : Type) [CommRing T] [Algebra k T] :
    Test (∏ᶜ W) T ≃ ∀ i, Test (W i) T where
  toFun := projection W
  invFun := gather W
  left_inv := gather_projection W
  right_inv p := funext (projection_gather W p)

lemma productTests_natural (p : Test (∏ᶜ W) T) (f : T →ₐ[k] B) (i : ι) :
    productTests W B (restrict p f) i = restrict (productTests W T p i) f :=
  Subtype.ext (Category.assoc (contra f) p.val (Pi.π W i).left)

end IsoComm.V19.Hilb.Punctual
