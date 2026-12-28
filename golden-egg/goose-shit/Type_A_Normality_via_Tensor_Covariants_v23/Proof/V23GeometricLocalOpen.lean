import Proof.V23GeometricLocal
import Proof.V23GeometricAttach

/-! # Local morphisms and morphisms between restricted sheaves -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric.Local
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

variable {X Y : Scheme.{0}} {T M : X.Modules} (a : Y ⟶ X) [IsOpenImmersion a]

lemma image_le (V : Y.Opens) : a ''ᵁ V ≤ a ''ᵁ ⊤ := Scheme.Hom.image_mono a le_top

lemma image_of_le {V : X.Opens} (h : V ≤ a ''ᵁ ⊤) : a ''ᵁ (a ⁻¹ᵁ V) = V :=
  (a.image_preimage_eq_opensRange_inf _).trans (inf_eq_right.mpr
    (h.trans (Set.image_subset_range _ _)))

def onOpen (f : Local T M (a ''ᵁ ⊤)) : T.restrict a ⟶ M.restrict a :=
  ⟨PresheafOfModules.homMk {
    app V := AddCommGrpCat.ofHom (app f (image_le a V.unop)).toAddMonoidHom
    naturality := by
      intro V W g
      ext x
      exact f.property (image_le a V.unop) (Scheme.Hom.image_mono a (leOfHom g.unop)) x }
    (fun V r x => _root_.map_smul (app f (image_le a V.unop)) ((a.appIso V.unop).inv r) (show Γ(T,a ''ᵁ V.unop) from x))⟩

lemma onOpen_injective : Function.Injective (onOpen (T:=T) (M:=M) a) := by
  intro f g h
  apply ext
  intro V hV x
  obtain ⟨W,rfl⟩ : ∃ W, a ''ᵁ W = V := ⟨_,image_of_le a hV⟩
  exact congrArg (fun k : T.restrict a ⟶ M.restrict a => k.app W x) h

def viaImage {β : X.Opens → Type} (f : ∀ W, β (a ''ᵁ W))
    (V : X.Opens) (h : V ≤ a ''ᵁ ⊤) : β V :=
  (image_of_le a h) ▸ f (a ⁻¹ᵁ V)

lemma viaImage_image {β : X.Opens → Type} (f : ∀ W, β (a ''ᵁ W))
    (W : Y.Opens) (h : a ''ᵁ W ≤ a ''ᵁ ⊤) :
    viaImage a f (a ''ᵁ W) h = f W := by
  suffices aux : ∀ Z (e : Z = W) (d : a ''ᵁ Z = a ''ᵁ W),
      (d ▸ f Z : β (a ''ᵁ W)) = f W from aux _ (a.preimage_image_eq W) (image_of_le a h)
  rintro _ rfl _
  rfl

def openApp (g : T.restrict a ⟶ M.restrict a) (W : Y.Opens) :
    Γ(T,a ''ᵁ W) →ₗ[Γ(X,a ''ᵁ W)] Γ(M,a ''ᵁ W) where
  toFun := g.app W
  map_add' _ _ := map_add (g.app W).hom _ _
  map_smul' r x := by
    have e := g.app_smul ((a.appIso W).hom r) x
    change g.app W ((a.appIso W).inv ((a.appIso W).hom r) • x) =
      (a.appIso W).inv ((a.appIso W).hom r) • (show Γ(M,a ''ᵁ W) from g.app W x) at e
    rw [← ConcreteCategory.comp_apply,Iso.hom_inv_id] at e
    exact e

lemma onOpen_surjective : Function.Surjective (onOpen (T:=T) (M:=M) a) := by
  intro g
  let f := viaImage (β:=fun V => Γ(T,V) →ₗ[Γ(X,V)] Γ(M,V)) a (openApp a g)
  refine ⟨⟨fun V h => f V h.down,?_⟩,?_⟩
  · intro V W hV h x
    obtain ⟨Y₁,rfl⟩ : ∃ Y₁, a ''ᵁ Y₁ = V := ⟨_,image_of_le a hV⟩
    obtain ⟨Y₂,rfl⟩ : ∃ Y₂, a ''ᵁ Y₂ = W := ⟨_,image_of_le a (h.trans hV)⟩
    have hy : Y₂ ≤ Y₁ := by
      rw [← a.preimage_image_eq Y₁,← a.preimage_image_eq Y₂]
      exact ((TopologicalSpace.Opens.map a.base).map (homOfLE h)).le
    dsimp only [f]
    rw [viaImage_image,viaImage_image]
    exact (raw_hom g hy x).symm
  · apply Scheme.Modules.hom_ext
    intro W
    ext x
    change f (a ''ᵁ W) (image_le a W) x = _
    dsimp only [f]
    rw [viaImage_image]
    rfl

end IsoComm.V19.Hilb.Geometric.Local
