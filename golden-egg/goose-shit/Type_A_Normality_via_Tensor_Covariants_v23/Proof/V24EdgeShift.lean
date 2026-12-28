import Proof.V24EdgeNatural

/-! # Intertwining operators under derived adjunction and cohomological shifts -/

noncomputable section
namespace IsoComm.V23.Edge
open CategoryTheory CategoryTheory.Limits DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 470000
attribute [local instance] HasDerivedCategory.standard

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

section
variable {F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C}
    [F.Additive] [G.CommShift ℤ] (adj : F ⊣ G)
    {X : DerivedCategory.Plus C} {Y : DerivedCategory.Plus D}

lemma adjointShift_commutes (k : ℤ) (a : X ⟶ X) (b : Y ⟶ Y)
    (f : X.obj ⟶ (G.obj Y).obj⟦k⟧) (h : a.hom ≫ f = f ≫ (G.map b).hom⟦k⟧') :
    (F.map a).hom ≫ adjointShift adj X Y k f =
      adjointShift adj X Y k f ≫ b.hom⟦k⟧' := by
  let e : (G.obj (Y⟦k⟧)).obj ≅ (G.obj Y).obj⟦k⟧ :=
    DerivedCategory.Plus.ι.mapIso ((G.commShiftIso k).app Y) ≪≫
      (DerivedCategory.Plus.ι.commShiftIso k).app _
  have he : (G.map b).hom⟦k⟧' ≫ e.inv = e.inv ≫ (G.map (b⟦k⟧')).hom := by
    have n₁ := DerivedCategory.Plus.ι.commShiftIso_inv_naturality (G.map b) k
    have n₂ := congrArg DerivedCategory.Plus.ι.map (G.commShiftIso_inv_naturality b k)
    simp only [Functor.map_comp] at n₂
    simp only [e,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv]
    erw [← Category.assoc,n₁,Category.assoc,n₂,Category.assoc]
    rfl
  have hu := change_commutes (Iso.refl X.obj) e.symm _ _ f h a.hom (G.map (b⟦k⟧')).hom
    (by simp) he
  exact change_commutes (Iso.refl _) ((DerivedCategory.Plus.ι.commShiftIso k).app Y) _ _ _
    (adjoint_commutes adj a (b⟦k⟧') _ hu) _ _ (by simp)
      (DerivedCategory.Plus.ι.commShiftIso_hom_naturality b k)

end

lemma shifted_commutes {X Y : DerivedCategory C} (r : ℤ) [X.IsLE (r-1)] [Y.IsGE r]
    (a : X ⟶ X) (b : Y ⟶ Y) (f : X ⟶ Y⟦(1 : ℤ)⟧) (h : a ≫ f = f ≫ b⟦(1 : ℤ)⟧') :
    (homologyFunctor C (r-1)).map a ≫ shiftedCohomology X Y r f =
      shiftedCohomology X Y r f ≫ (homologyFunctor C r).map b := by
  have hf := congrArg (homologyFunctor C (r-1)).map h
  simp only [Functor.map_comp] at hf
  exact change_commutes (Iso.refl _)
    (((homologyFunctor C 0).shiftIso 1 (r-1) r (by omega)).app Y) _ _ _ hf _ _
      (by simp) (((homologyFunctor C 0).shiftIso 1 (r-1) r (by omega)).hom.naturality b)

end IsoComm.V23.Edge
