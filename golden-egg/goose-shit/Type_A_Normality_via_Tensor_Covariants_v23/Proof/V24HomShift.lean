import Proof.V24TruncEdge
import Proof.V24AdjChange
import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Additive Hom equivalences with shifts and fully faithful inclusions -/

noncomputable section
namespace IsoComm.V23.Edge
open CategoryTheory CategoryTheory.Limits DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 440000
attribute [local instance] HasDerivedCategory.standard

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

def change {X Y U V : C} (e : X ≅ U) (d : Y ≅ V) :
    (X ⟶ Y) ≃+ (U ⟶ V) where
  toEquiv := e.homCongr d
  map_add' f g := by
    change e.inv ≫ (f + g) ≫ d.hom = (e.inv ≫ f ≫ d.hom) + (e.inv ≫ g ≫ d.hom)
    rw [Preadditive.add_comp,Preadditive.comp_add]

def full (F : C ⥤ D) [F.Faithful] [F.Full] [F.Additive] (X Y : C) :
    (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) :=
  AddEquiv.ofBijective F.mapAddHom ⟨F.map_injective,F.map_surjective⟩

end

section
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    {F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    {G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus C}
    [F.Additive] [G.CommShift ℤ] (adj : F ⊣ G)
    (X : DerivedCategory.Plus C) (Y : DerivedCategory.Plus D)

def adjoint :
    (X.obj ⟶ (G.obj Y).obj) ≃+ ((F.obj X).obj ⟶ Y.obj) :=
  (full DerivedCategory.Plus.ι X (G.obj Y)).symm.trans
    ((adj.homAddEquiv _ _).symm.trans (full DerivedCategory.Plus.ι (F.obj X) Y))

def adjointShift (a : ℤ) :
    (X.obj ⟶ (G.obj Y).obj⟦a⟧) ≃+ ((F.obj X).obj ⟶ Y.obj⟦a⟧) :=
  let e : (G.obj (Y⟦a⟧)).obj ≅ (G.obj Y).obj⟦a⟧ :=
    DerivedCategory.Plus.ι.mapIso ((G.commShiftIso a).app Y) ≪≫
      (DerivedCategory.Plus.ι.commShiftIso a).app _
  (change (Iso.refl _) e.symm).trans
    ((adjoint adj X (Y⟦a⟧)).trans (change (Iso.refl _)
      ((DerivedCategory.Plus.ι.commShiftIso a).app Y)))

end

section
variable {C : Type 1} [Category.{0} C] [Abelian C]
    (X Y : DerivedCategory C) (r : ℤ) [X.IsLE (r-1)] [Y.IsGE r]

def shiftedCohomology :
    (X ⟶ Y⟦(1 : ℤ)⟧) ≃+
      ((homologyFunctor C (r-1)).obj X ⟶ (homologyFunctor C r).obj Y) :=
  have : (Y⟦(1 : ℤ)⟧).IsGE (r-1) := TStructure.t.isGE_shift Y r 1 (r-1) (by omega)
  (cohomology X _ (r-1)).trans (change (Iso.refl _)
    (((homologyFunctor C 0).shiftIso 1 (r-1) r (by omega)).app Y))

end
end IsoComm.V23.Edge
