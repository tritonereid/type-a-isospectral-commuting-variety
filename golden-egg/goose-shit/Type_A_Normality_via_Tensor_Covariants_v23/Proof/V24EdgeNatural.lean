import Proof.V24HomShift

/-! # Compatibility of the Hom identifications with endomorphisms -/

noncomputable section
namespace IsoComm.V23.Edge
open CategoryTheory CategoryTheory.Limits DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 470000
attribute [local instance] HasDerivedCategory.standard

section
variable {C : Type*} [Category* C] [Preadditive C]

lemma change_commutes {X Y U V : C} (e : X ≅ U) (d : Y ≅ V)
    (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y) (h : a ≫ f = f ≫ b)
    (a' : U ⟶ U) (b' : V ⟶ V) (ha : a ≫ e.hom = e.hom ≫ a')
    (hb : b ≫ d.hom = d.hom ≫ b') :
    a' ≫ change e d f = change e d f ≫ b' := by
  change a' ≫ e.inv ≫ f ≫ d.hom = (e.inv ≫ f ≫ d.hom) ≫ b'
  rw [← cancel_epi e.hom,← Category.assoc,← ha,Category.assoc,e.hom_inv_id_assoc,
    ← Category.assoc,h,Category.assoc,hb,Category.assoc,Category.assoc,e.hom_inv_id_assoc]

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

lemma full_symm (X Y : DerivedCategory.Plus C) (f : X.obj ⟶ Y.obj) :
    (full DerivedCategory.Plus.ι X Y).symm f = ObjectProperty.homMk f := by
  apply (full DerivedCategory.Plus.ι X Y).injective
  rw [AddEquiv.apply_symm_apply]
  rfl

variable {F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C}
    [F.Additive] (adj : F ⊣ G)
    {X : DerivedCategory.Plus C} {Y : DerivedCategory.Plus D}

lemma adjoint_commutes (a : X ⟶ X) (b : Y ⟶ Y) (f : X.obj ⟶ (G.obj Y).obj)
    (h : a.hom ≫ f = f ≫ (G.map b).hom) :
    (F.map a).hom ≫ adjoint adj X Y f = adjoint adj X Y f ≫ b.hom := by
  let g := (full DerivedCategory.Plus.ι X (G.obj Y)).symm f
  have eg : g = ObjectProperty.homMk f := full_symm _ _ _
  have h' : a ≫ g = g ≫ G.map b := by
    rw [eg]
    exact ObjectProperty.hom_ext _ h
  exact congrArg (fun u : F.obj X ⟶ Y => u.hom)
    (adj.homEquiv_naturality_right_square a g g b h')

end IsoComm.V23.Edge
