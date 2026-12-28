import Proof.V23McKayBasic
import Proof.V23McKayChain
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The universal element for the module-valued Hom functor

The identity of T defines a map from the regular A-module to Hom(T,T).
This element represents Hom(T,-), even if the action map is not an
isomorphism. Its compatibility with right multiplication will identify
the degree-zero endomorphisms of the derived transform.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits HomologicalComplex
set_option maxHeartbeats 570000

variable {C : Type 1} [Category.{0} C] [Abelian C] {A : Type} [Ring A]

def evalOne (M : ModuleCat.{0} A) : (ModuleCat.of A A ⟶ M) ≃ M :=
  ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf A ℕ M).toEquiv

lemma evalOne_apply (M : ModuleCat.{0} A) (f : ModuleCat.of A A ⟶ M) :
    evalOne M f = f (1:A) := rfl

lemma evalOne_symm_apply (M : ModuleCat.{0} A) (x : M) (a : A) :
    (evalOne M).symm x a = a • x := rfl

abbrev single (X : C) : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) 0).obj X

instance single_projective (X : C) [Projective X] : (single X).IsKProjective :=
  CochainComplex.isKProjective_of_projective (single X) 0

variable (T : C) (ρ : A →+* (End T)ᵐᵒᵖ)

def universal : ModuleCat.of A A ⟶ (homFunctor T ρ).obj T :=
  (evalOne _).symm (𝟙 T)

lemma universal_apply (a : A) : universal T ρ a = (ρ a).unop.asHom := by
  exact (action T ρ T a (𝟙 T)).trans (Category.comp_id _)

lemma universal_one : universal T ρ (1:A) = 𝟙 T :=
  (evalOne ((homFunctor T ρ).obj T)).apply_symm_apply (𝟙 T)

lemma universal_map {Y : C} (f : T ⟶ Y) :
    evalOne _ (universal T ρ ≫ (homFunctor T ρ).map f) = f := by
  rw [evalOne_apply,ModuleCat.comp_apply,universal_one]
  exact Category.id_comp _

lemma universal_bijective (Y : C) :
    Function.Bijective (fun f : T ⟶ Y => universal T ρ ≫ (homFunctor T ρ).map f) := by
  rw [← Function.Bijective.of_comp_iff' (evalOne _).bijective]
  have h : ∀ f : T ⟶ Y, evalOne _ (universal T ρ ≫ (homFunctor T ρ).map f) = f :=
    universal_map T ρ
  exact ⟨fun f g e => (h f).symm.trans (e.trans (h g)),fun x => ⟨x,h x⟩⟩

lemma universal_right (g : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    g ≫ universal T ρ =
      universal T ρ ≫ (homFunctor T ρ).map (ρ (evalOne _ g)).unop.asHom := by
  apply (evalOne _).injective
  rw [universal_map,evalOne_apply,ModuleCat.comp_apply]
  exact universal_apply T ρ _

def universalChain : single (ModuleCat.of A A) ⟶
    ((homFunctor T ρ).mapHomologicalComplex (.up ℤ)).obj (single T) :=
  (HomologicalComplex.single _ (.up ℤ) 0).map (universal T ρ) ≫
    (singleMapHomologicalComplex (homFunctor T ρ) (.up ℤ) 0).inv.app T

lemma universalChain_right (g : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    (HomologicalComplex.single _ (.up ℤ) 0).map g ≫ universalChain T ρ =
      universalChain T ρ ≫ ((homFunctor T ρ).mapHomologicalComplex _).map
        ((HomologicalComplex.single _ (.up ℤ) 0).map (ρ (evalOne _ g)).unop.asHom) := by
  unfold universalChain
  rw [← Category.assoc,← Functor.map_comp,universal_right,Functor.map_comp,
    Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) ((singleMapHomologicalComplex (homFunctor T ρ) (.up ℤ) 0).inv.naturality _)

lemma universalChain_represents : Chain.Represents (homFunctor T ρ) (universalChain T ρ) := by
  intro i Y
  by_cases hi : i = 0
  · subst i
    let e := singleObjXSelf (.up ℤ) 0 T
    let d := singleObjXSelf (.up ℤ) 0 (ModuleCat.of A A)
    convert! ((d.symm.homCongr (Iso.refl _)).bijective.comp
      ((universal_bijective T ρ Y).comp ((e.homCongr (Iso.refl Y)).bijective))) using 1
    funext f
    simp only [universalChain,comp_f,single_map_f_self,e,d,singleMapHomologicalComplex_inv_app_self,
      Category.assoc,Iso.inv_hom_id_assoc,Function.comp_apply,Iso.homCongr_apply,Iso.refl_hom,
      Category.comp_id,Iso.symm_inv,Functor.map_comp]
  · have h := isZero_single_obj_X (.up ℤ) 0 T i hi
    have h' := isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of A A) i hi
    exact ⟨fun _ _ _ => h.eq_of_src _ _,fun _ => ⟨0,h'.eq_of_src _ _⟩⟩

end IsoComm.V23.McKay
