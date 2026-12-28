import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Universal fixed parts via a split averaging operator

The normalization is recorded as an endomorphism, so that an additive
functor can transport a splitting even when its target does not carry
the original scalar action. The resulting universal properties quantify
over all objects in the target category.
-/

noncomputable section
namespace IsoComm.V23.Fixed
open CategoryTheory CategoryTheory.Limits
variable {G : Type*} [Group G] {C : Type*} [Category* C] {X Y I J : C}
variable {ρ : G → (X ⟶ X)} {τ : G → (Y ⟶ Y)}

/-- Left group actions in a category, written in order of composition. -/
structure Laws (ρ : G → (X ⟶ X)) : Prop where
  one : ρ 1 = 𝟙 X
  mul : ∀ g h, ρ (g * h) = ρ h ≫ ρ g

/-- The monoid homomorphism of an action. -/
def Laws.hom (s : Laws ρ) : G →* CategoryTheory.End X where
  toFun g := .of (ρ g)
  map_one' := congrArg CategoryTheory.End.of s.one
  map_mul' g h := congrArg CategoryTheory.End.of (s.mul g h)

theorem Laws.map (s : Laws ρ) {D : Type*} [Category* D] (F : C ⥤ D) :
    Laws (fun g => F.map (ρ g)) where
  one := by rw [s.one, F.map_id]
  mul g h := by rw [s.mul, F.map_comp]

theorem Laws.transport (s : Laws ρ) (e : X ≅ Y)
    (he : ∀ g, ρ g ≫ e.hom = e.hom ≫ τ g) : Laws τ where
  one := by
    apply (cancel_epi e.hom).mp
    rw [← he, s.one, Category.id_comp, Category.comp_id]
  mul g h := by
    apply (cancel_epi e.hom).mp
    rw [← he, s.mul, Category.assoc, he, ← Category.assoc, he, Category.assoc]

variable [Fintype G] [Preadditive C]

theorem Laws.sum_fixed (s : Laws ρ) (g : G) : (∑ h, ρ h) ≫ ρ g = ∑ h, ρ h := by
  simp only [Preadditive.sum_comp, ← s.mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) ρ

theorem Laws.sum_coinvariant (s : Laws ρ) (g : G) : ρ g ≫ (∑ h, ρ h) = ∑ h, ρ h := by
  simp only [Preadditive.comp_sum, ← s.mul]
  exact Equiv.sum_comp (Equiv.mulRight g) ρ

/-- A split normalized averaging operator, with its invariant object. -/
structure Reynolds (ρ : G → (X ⟶ X)) (I : C) where
  action : Laws ρ
  incl : I ⟶ X
  proj : X ⟶ I
  weight : X ⟶ X
  split : incl ≫ proj = 𝟙 I
  norm : ∑ _ : G, weight = 𝟙 X
  avg : proj ≫ incl = (∑ g, ρ g) ≫ weight
  avg' : proj ≫ incl = weight ≫ (∑ g, ρ g)

namespace Reynolds
variable (s : Reynolds ρ I)

theorem fixed (g : G) : s.incl ≫ ρ g = s.incl := by
  calc
    _ = s.incl ≫ (s.proj ≫ s.incl) ≫ ρ g := by
      rw [← Category.assoc, ← Category.assoc, s.split, Category.id_comp]
    _ = s.incl ≫ s.proj ≫ s.incl := by
      rw [s.avg', Category.assoc, s.action.sum_fixed]
    _ = _ := by rw [← Category.assoc, s.split, Category.id_comp]

theorem coinvariant (g : G) : ρ g ≫ s.proj = s.proj := by
  calc
    _ = ρ g ≫ (s.proj ≫ s.incl) ≫ s.proj := by
      rw [Category.assoc s.proj, s.split, Category.comp_id]
    _ = (s.proj ≫ s.incl) ≫ s.proj := by
      rw [s.avg, ← Category.assoc, ← Category.assoc, s.action.sum_coinvariant]
    _ = _ := by rw [Category.assoc, s.split, Category.comp_id]

theorem lift_incl {T : C} (f : T ⟶ X) (hf : ∀ g, f ≫ ρ g = f) :
    (f ≫ s.proj) ≫ s.incl = f := by
  rw [Category.assoc, s.avg, ← Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [hf]
  rw [← Preadditive.comp_sum, s.norm, Category.comp_id]

theorem proj_desc {T : C} (f : X ⟶ T) (hf : ∀ g, ρ g ≫ f = f) :
    s.proj ≫ s.incl ≫ f = f := by
  rw [← Category.assoc, s.avg', Category.assoc, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [hf]
  rw [← Preadditive.sum_comp, s.norm, Category.id_comp]

/-- Universal for invariant maps into the object carrying the action. -/
theorem universal {T : C} (f : T ⟶ X) (hf : ∀ g, f ≫ ρ g = f) :
    ∃! u : T ⟶ I, u ≫ s.incl = f :=
  ⟨f ≫ s.proj, s.lift_incl f hf, fun u hu => by
    rw [← hu, Category.assoc, s.split, Category.comp_id]⟩

/-- The same object is universal for maps out of the orbits. -/
theorem couniversal {T : C} (f : X ⟶ T) (hf : ∀ g, ρ g ≫ f = f) :
    ∃! u : I ⟶ T, s.proj ≫ u = f :=
  ⟨s.incl ≫ f, s.proj_desc f hf, fun u hu => by
    rw [← hu, ← Category.assoc, s.split, Category.id_comp]⟩

/-- The cone over the action as a one-object diagram. -/
abbrev cone : Cone (SingleObj.functor s.action.hom) where
  pt := I
  π := SingleObj.natTrans s.incl (fun g => (Category.id_comp _).trans (s.fixed g).symm)

/-- The corresponding cocone of coinvariants. -/
abbrev cocone : Cocone (SingleObj.functor s.action.hom) where
  pt := I
  ι := SingleObj.natTrans s.proj (fun g => (s.coinvariant g).trans (Category.comp_id _).symm)

/-- The fixed object is a categorical limit of the action. -/
def isLimit : IsLimit s.cone where
  lift t := t.π.app (SingleObj.star G) ≫ s.proj
  fac t _ := s.lift_incl _ (fun g => t.w (show SingleObj.star G ⟶ SingleObj.star G from g))
  uniq t u hu := by
    change u = t.π.app (SingleObj.star G) ≫ s.proj
    rw [← hu (SingleObj.star G)]
    change u = (u ≫ s.incl) ≫ s.proj
    rw [Category.assoc, s.split, Category.comp_id]

/-- In characteristic zero the same splitting realizes the colimit. -/
def isColimit : IsColimit s.cocone where
  desc t := s.incl ≫ t.ι.app (SingleObj.star G)
  fac t _ := s.proj_desc _ (fun g => t.w (show SingleObj.star G ⟶ SingleObj.star G from g))
  uniq t u hu := by
    change u = s.incl ≫ t.ι.app (SingleObj.star G)
    rw [← hu (SingleObj.star G)]
    change u = s.incl ≫ s.proj ≫ u
    rw [← Category.assoc, s.split, Category.id_comp]

/-- Additive functors preserve this particular limit and colimit via
the image splitting, without any general preservation assumptions. -/
def map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Reynolds (fun g => F.map (ρ g)) (F.obj I) where
  action := s.action.map F
  incl := F.map s.incl
  proj := F.map s.proj
  weight := F.map s.weight
  split := by rw [← F.map_comp, s.split, F.map_id]
  norm := by rw [← F.map_sum, s.norm, F.map_id]
  avg := by rw [← F.map_comp, s.avg, F.map_comp, F.map_sum]
  avg' := by rw [← F.map_comp, s.avg', F.map_comp, F.map_sum]

/-- Change the chosen representative of the invariant object. -/
def change (a : J ≅ I) : Reynolds ρ J where
  action := s.action
  incl := a.hom ≫ s.incl
  proj := s.proj ≫ a.inv
  weight := s.weight
  split := by rw [Category.assoc, ← Category.assoc s.incl, s.split, Category.id_comp, a.hom_inv_id]
  norm := s.norm
  avg := by rw [Category.assoc, a.inv_hom_id_assoc, s.avg]
  avg' := by rw [Category.assoc, a.inv_hom_id_assoc, s.avg']

/-- Transport along an equivariant comparison. -/
def transport (e : X ≅ Y) (he : ∀ g, ρ g ≫ e.hom = e.hom ≫ τ g) :
    Reynolds τ I where
  action := s.action.transport e he
  incl := s.incl ≫ e.hom
  proj := e.inv ≫ s.proj
  weight := e.inv ≫ s.weight ≫ e.hom
  split := by rw [Category.assoc, e.hom_inv_id_assoc, s.split]
  norm := by rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, s.norm,
    Category.id_comp, e.inv_hom_id]
  avg := by
    apply (cancel_epi e.hom).mp
    rw [Category.assoc e.inv, e.hom_inv_id_assoc, ← Category.assoc, s.avg, Category.assoc,
      ← Category.assoc e.hom, Preadditive.comp_sum]
    simp only [← he]
    rw [← Preadditive.sum_comp, Category.assoc, e.hom_inv_id_assoc]
  avg' := by
    apply (cancel_epi e.hom).mp
    rw [Category.assoc e.inv, e.hom_inv_id_assoc, ← Category.assoc, s.avg', Category.assoc,
      ← Category.assoc e.hom, e.hom_inv_id_assoc, Category.assoc,
      Preadditive.comp_sum]
    simp only [← he]
    rw [← Preadditive.sum_comp]

end Reynolds
end IsoComm.V23.Fixed
