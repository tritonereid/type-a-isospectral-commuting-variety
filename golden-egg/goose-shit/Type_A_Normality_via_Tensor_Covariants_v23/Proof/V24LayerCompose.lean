import Proof.V24AdjChange
import Proof.V24IntegralExact
import Proof.V24LocExtension

/-! # Equality of morphisms after iterated restriction -/

noncomputable section
namespace IsoComm.V23.Restriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 80000

lemma map_iff {C D : Type 1} [Category.{1} C] [Category.{1} D] {F G : C ⥤ D}
    (e : F ≅ G) {X Y : C} (f g : X ⟶ Y) : F.map f = F.map g ↔ G.map f = G.map g := by
  rw [← cancel_mono (e.hom.app Y),e.hom.naturality,e.hom.naturality, cancel_epi]

section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [EnoughInjectives D] in
lemma exact_iff {X Y : DerivedCategory.Plus C} (f g : X ⟶ Y) :
    F.rightDerivedFunctorPlus.map f = F.rightDerivedFunctorPlus.map g ↔
      F.mapDerivedCategory.map f.hom = F.mapDerivedCategory.map g.hom :=
  (DerivedCategory.Plus.ι.map_injective.eq_iff).symm.trans
    (map_iff (Integral.exactIso F).symm f g)

lemma comp_iff {X Y : DerivedCategory.Plus C} (f g : X ⟶ Y) :
    (F ⋙ G).rightDerivedFunctorPlus.map f = (F ⋙ G).rightDerivedFunctorPlus.map g ↔
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlus.map f) =
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlus.map g) := by
  rw [exact_iff, exact_iff G]
  let e : DerivedCategory.Plus.ι ⋙ (F ⋙ G).mapDerivedCategory ≅
      F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ G.mapDerivedCategory :=
    Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso F G).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Integral.exactIso F) _ ≪≫ Functor.associator _ _ _
  exact map_iff e f g

end

variable {X Y Z : Scheme.{0}} (i : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion i] [IsOpenImmersion j]
    {K L : DerivedCategory.Plus Z.Modules}

abbrev res {A B : Scheme.{0}} (u : A ⟶ B) [IsOpenImmersion u] :=
  (restrictFunctor u).rightDerivedFunctorPlus

lemma composite (f g : K ⟶ L) :
    (res (i ≫ j)).map f = (res (i ≫ j)).map g ↔
      (res i).map ((res j).map f) = (res i).map ((res j).map g) :=
  (map_iff (DerivedOpen.changeIso (restrictFunctorComp i j)) f g).trans (comp_iff _ _ f g)

lemma identity (f g : K ⟶ L) : (res (𝟙 Z)).map f = (res (𝟙 Z)).map g ↔ f = g := by
  refine (map_iff (DerivedOpen.changeIso restrictFunctorId) f g).trans ?_
  rw [exact_iff]
  exact (map_iff (Functor.mapDerivedCategoryIdIso Z.Modules) f.hom g.hom).trans
    (DerivedCategory.Plus.ι.map_injective.eq_iff)

lemma coincide {u v : X ⟶ Z} [IsOpenImmersion u] [IsOpenImmersion v] (h : u = v)
    (f g : K ⟶ L) : (res u).map f = (res u).map g ↔ (res v).map f = (res v).map g := by
  subst v
  rfl

lemma of_iso (e : Y ≅ Z) (f g : K ⟶ L) :
    (res e.hom).map f = (res e.hom).map g ↔ f = g := by
  refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
  have hh := (composite e.inv e.hom f g).mpr (congrArg (res e.inv).map h)
  exact (identity _ _).mp ((coincide e.inv_hom_id _ _).mp hh)

lemma top (f g : K ⟶ L) :
    (Support.onOpen (⊤ : Z.Opens)).map f = (Support.onOpen (⊤ : Z.Opens)).map g ↔
      f = g := of_iso Z.topIso f g

end IsoComm.V23.Restriction
