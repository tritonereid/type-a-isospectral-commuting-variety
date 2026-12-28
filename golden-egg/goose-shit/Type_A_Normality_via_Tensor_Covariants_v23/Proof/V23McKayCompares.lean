import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Testing full faithfulness on a generator

For a triangulated functor F, consider objects X on which the map of
Hom groups out of X is bijective for every target. This property is
triangulated and stable under retracts. The proof uses exactness of Hom
on distinguished triangles in the two categories.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits Pretriangulated
open scoped ZeroObject
set_option maxHeartbeats 450000

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

def compares : ObjectProperty C :=
  fun X => ∀ Y : C, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

instance : (compares F).IsStableUnderRetracts where
  of_retract {X Y} r hY Z := by
    constructor
    · intro f g hfg
      have h : r.r ≫ f = r.r ≫ g := (hY Z).1 (by rw [F.map_comp,F.map_comp,hfg])
      exact (cancel_epi r.r).mp h
    · intro f
      obtain ⟨g,hg⟩ := (hY Z).2 (F.map r.r ≫ f)
      exact ⟨r.i ≫ g,by rw [F.map_comp,hg,← Category.assoc,← F.map_comp,r.retract,
        F.map_id,Category.id_comp]⟩

lemma map_bijective_of_iso {X Y Z : C} (e : Y ≅ Z)
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X ⟶ Z) → _) := by
  rw [← Function.Bijective.of_comp_iff _ ((Iso.refl X).homCongr e).bijective]
  convert! (((Iso.refl (F.obj X)).homCongr (F.mapIso e)).bijective.comp h) using 1
  funext f
  simp

variable [HasShift C ℤ] [HasShift D ℤ] [F.CommShift ℤ]

lemma map_bijective_shift (X Y : C) (n : ℤ)
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : (X⟦n⟧ ⟶ Y⟦n⟧) → _) := by
  let f := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)
  let g := Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)
  let e := (F.commShiftIso n)
  rw [← Function.Bijective.of_comp_iff _ (f.map_bijective X Y)]
  convert! ((((e.app X).symm.homCongr (e.app Y).symm).bijective).comp
    ((g.map_bijective _ _).comp h)) using 1
  funext a
  simp only [Function.comp_apply,Iso.homCongr_apply,Iso.symm_inv,Iso.symm_hom]
  erw [← Category.assoc,← F.commShiftIso_hom_naturality,Category.assoc,
    Iso.hom_inv_id_app,Category.comp_id]

instance : (compares F).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift := fun X hX Y =>
        map_bijective_of_iso F ((shiftFunctor C n).objObjPreimageIso Y)
          (map_bijective_shift F X _ n (hX _)) }

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [F.IsTriangulated]

instance : (compares F).ContainsZero where
  exists_zero := ⟨0,isZero_zero _,fun _ =>
    ⟨fun _ _ _ => (isZero_zero _).eq_of_src _ _,
      fun _ => ⟨0,(F.map_isZero (isZero_zero _)).eq_of_src _ _⟩⟩⟩

lemma mapped_factor (T : Triangle C) (hT : T ∈ distTriang C)
    {Y : D} (g : F.obj T.obj₃ ⟶ Y) (hg : F.map T.mor₂ ≫ g = 0) :
    ∃ f : F.obj (T.obj₁⟦(1:ℤ)⟧) ⟶ Y, g = F.map T.mor₃ ≫ f := by
  obtain ⟨f,hf⟩ := Triangle.yoneda_exact₃ _ (F.map_distinguished _ hT) g hg
  exact ⟨(F.commShiftIso 1).hom.app _ ≫ f,hf.trans (Category.assoc _ _ _)⟩

lemma compares_cone_surj (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : compares F T.obj₁) (h₂ : compares F T.obj₂) (Y : C) :
    Function.Surjective (F.map : (T.obj₃ ⟶ Y) → _) := by
  intro g
  obtain ⟨f,hf⟩ := (h₂ Y).2 (F.map T.mor₂ ≫ g)
  have hz : T.mor₁ ≫ f = 0 := (h₁ Y).1 (by
    rw [F.map_comp,hf,← Category.assoc,← F.map_comp,
      comp_distTriang_mor_zero₁₂ _ hT,F.map_zero,zero_comp,F.map_zero])
  obtain ⟨f',rfl⟩ := T.yoneda_exact₂ hT f hz
  obtain ⟨k,hk⟩ := mapped_factor F T hT (g - F.map f') (by
    rw [Preadditive.comp_sub,← F.map_comp,hf,sub_self])
  obtain ⟨l,rfl⟩ := ((compares F).le_shift (1:ℤ) _ h₁ Y).2 k
  exact ⟨T.mor₃ ≫ l + f',by rw [F.map_add,F.map_comp,← hk,sub_add_cancel]⟩

lemma compares_cone_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : compares F T.obj₁) (h₂ : compares F T.obj₂) (Y : C)
    (f : T.obj₃ ⟶ Y) (hf : F.map f = 0) : f = 0 := by
  obtain ⟨k,rfl⟩ := T.yoneda_exact₃ hT f ((h₂ Y).1
    (by rw [F.map_comp,hf,comp_zero,F.map_zero]))
  rw [F.map_comp] at hf
  obtain ⟨g,hg⟩ := mapped_factor F T.rotate (rot_of_distTriang _ hT) (F.map k) hf
  obtain ⟨l,rfl⟩ := ((compares F).le_shift (1:ℤ) _ h₂ Y).2 g
  have hk : k = T.rotate.mor₃ ≫ l :=
    ((compares F).le_shift (1:ℤ) _ h₁ Y).1 (by rw [F.map_comp,hg])
  rw [hk,← Category.assoc]
  exact (congrArg (· ≫ l) (comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang _ hT))).trans
    zero_comp

instance : (compares F).IsTriangulatedClosed₃ :=
  ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT h₁ h₂ Y =>
    ⟨fun f g h => sub_eq_zero.mp (compares_cone_zero F T hT h₁ h₂ Y (f-g)
      (by rw [F.map_sub,h,sub_self])), compares_cone_surj F T hT h₁ h₂ Y⟩

instance : (compares F).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

end IsoComm.V23.McKay
