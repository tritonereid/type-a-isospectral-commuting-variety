import Proof.V23PushforwardExtend

/-! # Extending a commutative square of additive functors to complexes -/

noncomputable section
namespace IsoComm.V23.Swap
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ComplexShape (embeddingUpNat)
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D E F : Type 1}
  [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} F]
  [Abelian C] [Abelian D] [Abelian E] [Abelian F]
  (r : C ⥤ D) (a : D ⥤ F) (b : C ⥤ E) (p : E ⥤ F)
  [r.Additive] [a.Additive] [b.Additive] [p.Additive]
  (e : r ⋙ a ≅ b ⋙ p)

def squareIso (K : CochainComplex C ℕ) :
    (a.mapHomologicalComplex _).obj ((Affine.mapped r K).extend embeddingUpNat) ≅
      (p.mapHomologicalComplex _).obj
        ((b.mapHomologicalComplex _).obj (K.extend embeddingUpNat)) :=
  (a.mapHomologicalComplex _).mapIso (Affine.extendIso r K) ≪≫
    (Functor.mapHomologicalComplexCompIso e (.up ℤ)).app (K.extend embeddingUpNat)

theorem squareIso_natural {K L : CochainComplex C ℕ} (u : K ⟶ L) :
    CommSq ((a.mapHomologicalComplex _).map
      (extendMap ((r.mapHomologicalComplex _).map u) embeddingUpNat))
      (squareIso r a b p e K).hom (squareIso r a b p e L).hom
      ((p.mapHomologicalComplex _).map
        ((b.mapHomologicalComplex _).map (extendMap u embeddingUpNat))) := by
  have h := (a.mapHomologicalComplex _).map_commSq (Affine.extendIso_natural r u)
  have k := CommSq.mk ((Functor.mapHomologicalComplexCompIso e (.up ℤ)).hom.naturality
    (extendMap u embeddingUpNat))
  exact h.vert_comp k

end IsoComm.V23.Swap
