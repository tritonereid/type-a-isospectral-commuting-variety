import Proof.V23McKayYoneda
import Proof.V23McKayCompares

/-!
# Representation of Hom by the derived transform

Precomposition by the universal element gives a bijection between
maps out of T and maps out of the regular module into the derived
transform. The statement holds for every bounded-below target and
every right A-action on T.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 86000

variable {C : Type 1} [Category.{0} C] [Abelian C] [EnoughInjectives C]
  {A : Type} [Ring A] (T : C) (ρ : A →+* (End T)ᵐᵒᵖ)

abbrev singlePlus : CochainComplex.Plus C := ⟨single T,0,inferInstance⟩

abbrev unitMap (K : CochainComplex.Plus C) :
    Q.obj (((homFunctor T ρ).mapHomologicalComplex (.up ℤ)).obj K.obj) ⟶
      (transform T ρ).obj (DerivedCategory.Plus.Q.obj K) :=
  DerivedCategory.Plus.ι.map ((homFunctor T ρ).rightDerivedFunctorPlusUnit.app K)

lemma unitMap_natural {K L : CochainComplex.Plus C} (f : K ⟶ L) :
    unitMap T ρ K ≫ (transform T ρ).map (DerivedCategory.Plus.Q.map f) =
      Q.map (((homFunctor T ρ).mapHomologicalComplex (.up ℤ)).map f.hom) ≫ unitMap T ρ L :=
  (DerivedCategory.Plus.ι.congr_map
    ((homFunctor T ρ).rightDerivedFunctorPlusUnit.naturality f)).symm

def comparison : regular A ⟶ (transform T ρ).obj (origin T) :=
  Q.map (universalChain T ρ) ≫ unitMap T ρ (singlePlus T)

lemma comparison_natural (K : CochainComplex.Plus C) (f : single T ⟶ K.obj) :
    comparison T ρ ≫ (transform T ρ).map
      (ObjectProperty.homMk (X:=origin T) (Y:=DerivedCategory.Plus.Q.obj K) (Q.map f)) =
    Q.map (Chain.mapped (homFunctor T ρ) (universalChain T ρ) f) ≫ unitMap T ρ K := by
  let g : singlePlus T ⟶ K := ObjectProperty.homMk f
  change (Q.map (universalChain T ρ) ≫ unitMap T ρ (singlePlus T)) ≫
    (transform T ρ).map (DerivedCategory.Plus.Q.map g) = _
  rw [Category.assoc,unitMap_natural,← Category.assoc,← Q.map_comp]
  rfl

lemma comparison_right (g : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    (singleFunctor _ 0).map g ≫ comparison T ρ =
      comparison T ρ ≫ (transform T ρ).map
        ((DerivedCategory.Plus.singleFunctor C 0).map (ρ (evalOne _ g)).unop.asHom) := by
  let f := (HomologicalComplex.single C (.up ℤ) 0).map (ρ (evalOne _ g)).unop.asHom
  refine Eq.trans ?_ (comparison_natural T ρ (singlePlus T) f).symm
  change Q.map ((HomologicalComplex.single _ (.up ℤ) 0).map g) ≫
    Q.map (universalChain T ρ) ≫ unitMap T ρ (singlePlus T) = _
  rw [← Category.assoc,← Q.map_comp,universalChain_right]

lemma comparison_injective (K : CochainComplex.Plus C) [K.obj.IsKInjective]
    [IsIso (unitMap T ρ K)] : Function.Bijective
    (fun f : origin T ⟶ DerivedCategory.Plus.Q.obj K =>
      comparison T ρ ≫ (transform T ρ).map f) := by
  let b := fun f : Q.obj (single T) ⟶ Q.obj K.obj =>
    comparison T ρ ≫ (transform T ρ).map
      (ObjectProperty.homMk (X:=origin T) (Y:=DerivedCategory.Plus.Q.obj K) f) ≫ inv (unitMap T ρ K)
  have hb := Chain.derived_bijective (K:=K.obj) (homFunctor T ρ)
    (universalChain T ρ) (universalChain_represents T ρ) b (by
      intro f
      unfold b
      rw [← Category.assoc,comparison_natural,Category.assoc,IsIso.hom_inv_id,Category.comp_id])
  have he := (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).map_bijective
    (origin T) (DerivedCategory.Plus.Q.obj K)
  convert! (((Iso.refl (regular A)).homCongr (asIso (unitMap T ρ K))).bijective.comp
    (hb.comp he)) using 1
  funext f
  simp only [Function.comp_apply,Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,
    asIso_hom]
  change _ = (comparison T ρ ≫ (transform T ρ).map f ≫ inv (unitMap T ρ K)) ≫ unitMap T ρ K
  rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

theorem comparison_bijective (Y : DerivedCategory.Plus C) :
    Function.Bijective (fun f : origin T ⟶ Y => comparison T ρ ≫ (transform T ρ).map f) := by
  obtain ⟨n,hn⟩ := Y.property
  have : Y.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff Y n).mp hn
  obtain ⟨L,_,⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y n
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have : K.obj.IsKInjective := inferInstanceAs (CochainComplex.IsKInjective
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L.obj))
  have : IsIso (unitMap T ρ K) := by
    unfold unitMap K
    infer_instance
  rw [← Function.Bijective.of_comp_iff _ ((Iso.refl (origin T)).homCongr e).bijective]
  convert! (((Iso.refl (regular A)).homCongr ((transform T ρ).mapIso e)).bijective.comp
    (comparison_injective T ρ K)) using 1
  funext f
  simp only [Function.comp_apply,Iso.homCongr_apply,Iso.refl_inv,Category.id_comp,
    Functor.map_comp,Category.assoc,Functor.mapIso_hom]

theorem compares_origin [IsIso (comparison T ρ)] : compares (transform T ρ) (origin T) := by
  intro Y
  let e := (asIso (comparison T ρ)).symm.homCongr
    (Iso.refl ((transform T ρ).obj Y))
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  convert! comparison_bijective T ρ Y using 1
  funext f
  simp [e]

end IsoComm.V23.McKay
