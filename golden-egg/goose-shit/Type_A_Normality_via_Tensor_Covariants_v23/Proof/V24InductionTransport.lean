import Proof.V24InductionRestrict
import Proof.V24LayerCheck

/-! # Transport of an equivariant lifting problem across an open isomorphism -/

noncomputable section
namespace IsoComm.V23.Induction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 92000
open Restriction

section
variable {C D E : Type 1} [Category.{1} C] [Category.{1} D] [Category.{1} E]
    {F : C ⥤ D} {S : D ⥤ E} {G : C ⥤ E} (e : F ⋙ S ≅ G)
    {A B : C} (f : G.obj A ⟶ G.obj B)

include e in
lemma transfer [S.Full] [S.Faithful] :
    ∃ v : F.obj A ⟶ F.obj B,
      (∀ (a : A ⟶ A) (b : B ⟶ B), G.map a ≫ f = f ≫ G.map b → F.map a ≫ v = v ≫ F.map b) ∧
      ∀ g : A ⟶ B, F.map g = v → G.map g = f := by
  obtain ⟨v,hv⟩ := S.map_surjective (e.hom.app A ≫ f ≫ e.inv.app B)
  refine ⟨v,?_,?_⟩
  · intro a b hab
    apply S.map_injective
    have ha : S.map (F.map a) ≫ e.hom.app A = e.hom.app A ≫ G.map a := e.hom.naturality a
    have hb : G.map b ≫ e.inv.app B = e.inv.app B ≫ S.map (F.map b) := e.inv.naturality b
    rw [S.map_comp,S.map_comp,hv,← Category.assoc,ha]
    simp only [Category.assoc,← hb]
    rw [← Category.assoc (G.map a),hab,Category.assoc f]
  · intro g hg
    have ht : S.map (F.map g) ≫ e.hom.app B = e.hom.app A ≫ G.map g := e.hom.naturality g
    rw [hg,hv,Category.assoc,Category.assoc,e.inv_hom_id_app,Category.comp_id,
      cancel_epi] at ht
    exact ht.symm
end

open Layers Parts Support
variable (n m r : ℕ)

abbrev ambient (n m : ℕ) := DerivedCategory.Plus (space n m).Modules
abbrev here (n m r : ℕ) := onOpen (U n m r)
abbrev below (n m r : ℕ) := here n m r ⋙ forgetLayer n m r

def identify :
    below n m r ⋙ res (prevIso n m r).hom ≅ here n m (r-1) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (succession _ _ (factor (n:=n) (m:=m) (r:=r))) ≪≫
    succession (go n m (Nat.sub_le r 1)) (U n m r).ι (Scheme.homOfLE_ι _ _)

lemma previous {A B : ambient n m}
    (f : (here n m (r-1)).obj A ⟶ (here n m (r-1)).obj B) :
    ∃ v : (below n m r).obj A ⟶ (below n m r).obj B,
      (∀ (a : A ⟶ A) (b : B ⟶ B),
        (here n m (r-1)).map a ≫ f = f ≫ (here n m (r-1)).map b →
        (below n m r).map a ≫ v = v ≫ (below n m r).map b) ∧
      ∀ g : A ⟶ B, (below n m r).map g = v → (here n m (r-1)).map g = f := by
  have : (res (prevIso n m r).hom).Full := resFull _
  have : (res (prevIso n m r).hom).Faithful := inferInstanceAs (resEquiv (prevIso n m r)).functor.Faithful
  exact transfer (identify n m r) f

theorem topFull : (here n m (n+m)).Full := by
  unfold here
  rw [Layers.full]
  exact resFull (space n m).topIso

end IsoComm.V23.Induction
