import Proof.V24RingedSky
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Stalks of the scheme-theoretic module pullback

A map from a stalk of a pullback is a map to a skyscraper. By adjunction it
corresponds to a map to the pushed skyscraper, whose point module is obtained
by restricting scalars along the stalk map. The scalar extension adjunction
therefore gives the required tensor product, naturally in the sheaf.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules
open TopCat Opposite FlatPull Support
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000

variable {X Y : Scheme.{0}} {x : X}

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (F G : C ⥤ D)
  (e : ∀ (M : C) (N : D), (F.obj M ⟶ N) ≃ (G.obj M ⟶ N))
  (hr : ∀ {M : C} {N N' : D} (f : F.obj M ⟶ N) (g : N ⟶ N'),
    e M N' (f ≫ g) = e M N f ≫ g)
  (hl : ∀ {M M' : C} {N : D} (f : M' ⟶ M) (g : F.obj M ⟶ N),
    e M' N (F.map f ≫ g) = G.map f ≫ e M N g)

include hr hl in
def representingIso : G ≅ F where
  hom :=
    { app := fun M => e M _ (𝟙 _)
      naturality := by
        intro M M' f
        rw [← hl, ← hr, Category.id_comp, Category.comp_id] }
  inv :=
    { app := fun M => (e M _).symm (𝟙 _)
      naturality := by
        intro M M' f
        apply (e M _).injective
        rw [hl, hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Category.id_comp, Category.comp_id] }
  hom_inv_id := by
    ext M
    change e M _ (𝟙 _) ≫ (e M _).symm (𝟙 _) = 𝟙 _
    rw [← hr, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    ext M
    apply (e M _).injective
    change e M _ ((e M _).symm (𝟙 _) ≫ e M _ (𝟙 _)) = e M _ (𝟙 _)
    rw [hr, Equiv.apply_symm_apply, Category.id_comp]

end

variable (p : X ⟶ Y) (x : X)

abbrev geometricStalk : Y.Modules ⥤ ModuleCat.{0} (X.presheaf.stalk x) :=
  Scheme.Modules.pullback p ⋙ linearStalk x

abbrev tensorStalk : Y.Modules ⥤ ModuleCat.{0} (X.presheaf.stalk x) :=
  linearStalk (p x) ⋙ ModuleCat.extendScalars (p.stalkMap x).hom

def tensorEquiv (M : Y.Modules) (N : ModuleCat.{0} (X.presheaf.stalk x)) :
    ((geometricStalk p x).obj M ⟶ N) ≃ ((tensorStalk p x).obj M ⟶ N) :=
  (skyscraperEquiv (skyModel x N) _).trans
    (((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M _).trans
      ((skyscraperEquiv (pushModel x N p) M).symm.trans
        ((ModuleCat.extendRestrictScalarsAdj (p.stalkMap x).hom).homEquiv _ _).symm))

lemma tensorEquiv_apply (M : Y.Modules) (N : ModuleCat.{0} (X.presheaf.stalk x))
    (a : (geometricStalk p x).obj M ⟶ N) :
    tensorEquiv p x M N a =
      ((ModuleCat.extendRestrictScalarsAdj (p.stalkMap x).hom).homEquiv _ _).symm
        (readHom (pushModel x N p)
          ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M _
            ((skyModel x N).realize a))) := rfl

lemma tensorEquiv_right {M : Y.Modules} {N N' : ModuleCat.{0} (X.presheaf.stalk x)}
    (a : (geometricStalk p x).obj M ⟶ N) (b : N ⟶ N') :
    tensorEquiv p x M N' (a ≫ b) = tensorEquiv p x M N a ≫ b := by
  rw [tensorEquiv_apply, tensorEquiv_apply, realize_comp, Adjunction.homEquiv_naturality_right,
    push_overPoint, readHom_comp, Adjunction.homEquiv_naturality_right_symm]

lemma tensorEquiv_left {M M' : Y.Modules} {N : ModuleCat.{0} (X.presheaf.stalk x)}
    (a : M' ⟶ M) (b : (geometricStalk p x).obj M ⟶ N) :
    tensorEquiv p x M' N ((geometricStalk p x).map a ≫ b) =
      (tensorStalk p x).map a ≫ tensorEquiv p x M N b := by
  rw [tensorEquiv_apply, tensorEquiv_apply]
  change ((ModuleCat.extendRestrictScalarsAdj (p.stalkMap x).hom).homEquiv _ _).symm
    (readHom (pushModel x N p) ((Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv M' _
      ((skyModel x N).realize ((linearStalk x).map ((Scheme.Modules.pullback p).map a) ≫ b)))) = _
  rw [realize_precomp, Adjunction.homEquiv_naturality_left, readHom,
    CategoryTheory.Functor.map_comp, Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- The natural stalk formula for pullback along an arbitrary scheme morphism. -/
def tensorIso : geometricStalk p x ≅ tensorStalk p x :=
  (representingIso _ _ (tensorEquiv p x) (tensorEquiv_right p x) (tensorEquiv_left p x)).symm

end IsoComm.V23.Ringed
