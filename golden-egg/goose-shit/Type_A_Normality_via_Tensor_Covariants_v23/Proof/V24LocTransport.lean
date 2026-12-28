import Proof.V24LocMaps

/-! # Transport of a localization triangle and of its obstruction map -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 70000

section
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {X Y Z : C}

def Completes (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ d : Z ⟶ X⟦(1 : ℤ)⟧, Triangle.mk f g d ∈ distTriang C

lemma complete_move {T : Triangle C} (ht : T ∈ distTriang C)
    (f : X ⟶ Y) (g : Y ⟶ Z) (a : T.obj₁ ≅ X) (b : T.obj₂ ≅ Y) (c : T.obj₃ ≅ Z)
    (h : T.mor₁ ≫ b.hom = a.hom ≫ f) (h' : T.mor₂ ≫ c.hom = b.hom ≫ g) :
    Completes f g := by
  let d := c.inv ≫ T.mor₃ ≫ a.hom⟦(1 : ℤ)⟧'
  refine ⟨d,isomorphic_distinguished _ ht _ (Triangle.isoMk T (Triangle.mk f g d)
    a b c h h' ?_).symm⟩
  exact (Iso.hom_inv_id_assoc c _).symm

lemma extend_iff {f : X ⟶ Y} {g : Y ⟶ Z} {d : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g d ∈ distTriang C) {A : C} (w : A ⟶ Z) :
    (∃ u : A ⟶ Y, u ≫ g = w) ↔ w ≫ d = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [Category.assoc,show g ≫ d = 0 from comp_distTriang_mor_zero₂₃ _ ht,comp_zero]
  · intro h
    obtain ⟨u,hu⟩ := Triangle.coyoneda_exact₃ _ ht w h
    exact ⟨u,hu.symm⟩

lemma extend_unique {f : X ⟶ Y} {g : Y ⟶ Z} (ht : Completes f g) {A : C}
    (h : Subsingleton (A ⟶ X)) {u v : A ⟶ Y} (e : u ≫ g = v ≫ g) : u = v := by
  obtain ⟨d,hd⟩ := ht
  obtain ⟨w,hw⟩ := Triangle.coyoneda_exact₂ _ hd (u-v)
    (by change (u-v) ≫ g = 0; rw [Preadditive.sub_comp,e,sub_self])
  exact sub_eq_zero.mp (hw.trans (by rw [h.elim w 0, zero_comp]))

end
end IsoComm.V23.Support
