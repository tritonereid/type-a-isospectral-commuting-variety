import Proof.V23PushforwardExtend

/-!
# Moving the resolution calculation from natural to integer degrees

The square for the comparison maps commutes after extension by zero.
-/

noncomputable section
namespace IsoComm.V23.Integral
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ComplexShape (embeddingUpNat)
open Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000

variable {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
    [Abelian C] [Abelian D] [Abelian B]

lemma extendIso_hom_f (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) (i : ℕ) :
    (extendIso F K).hom.f (.ofNat i) =
      ((mapped F K).extendXIso embeddingUpNat (i:=i) (i':=.ofNat i) rfl).hom ≫
        F.map (K.extendXIso embeddingUpNat (i:=i) (i':=.ofNat i) rfl).inv := rfl

lemma extendIso_inv_f (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) (i : ℕ) :
    (extendIso F K).inv.f (.ofNat i) =
      F.map (K.extendXIso embeddingUpNat (i:=i) (i':=.ofNat i) rfl).hom ≫
        ((mapped F K).extendXIso embeddingUpNat (i:=i) (i':=.ofNat i) rfl).inv := rfl

variable {F : C ⥤ D} {G : D ⥤ B} {P : C ⥤ B}
    [F.Additive] [G.Additive] [P.Additive] (τ : P ⟶ F ⋙ G)
    {K : CochainComplex C ℕ} {L : CochainComplex D ℕ}
    (φ : (F.mapHomologicalComplex _).obj K ⟶ L)

abbrev extendTo : (F.mapHomologicalComplex _).obj (K.extend embeddingUpNat) ⟶
    L.extend embeddingUpNat :=
  (extendIso F K).inv ≫ extendMap φ embeddingUpNat

lemma extension_comm :
    extendMap ((τ.mapHomologicalComplex _).app K ≫
      (G.mapHomologicalComplex _).map φ) embeddingUpNat ≫ (extendIso G L).hom =
    (extendIso P K).hom ≫ (τ.mapHomologicalComplex _).app (K.extend embeddingUpNat) ≫
      (G.mapHomologicalComplex _).map (extendTo (F:=F) (K:=K) φ) := by
  ext i
  cases i with
  | negSucc i =>
    apply ((mapped P K).isZero_extend_X embeddingUpNat _ _).eq_of_src
    intro j h
    change Int.ofNat j = Int.negSucc i at h
    cases h
  | ofNat i =>
    simp only [comp_f,extendTo,extendIso_hom_f,extendIso_inv_f,
      extendMap_f _ embeddingUpNat (i:=i) (i':=.ofNat i) rfl,
      NatTrans.mapHomologicalComplex_app_f,Functor.mapHomologicalComplex_map_f]
    simp [mapped,← CategoryTheory.Functor.map_comp,τ.naturality_assoc]

lemma extension_quasi
    (hq : QuasiIso ((τ.mapHomologicalComplex _).app K ≫ (G.mapHomologicalComplex _).map φ)) :
    QuasiIso ((τ.mapHomologicalComplex _).app (K.extend embeddingUpNat) ≫
      (G.mapHomologicalComplex _).map (extendTo (F:=F) (K:=K) φ)) := by
  rw [← quasiIso_iff_comp_left (extendIso P K).hom,
    ← extension_comm τ (F:=F) (K:=K) φ]
  infer_instance

end IsoComm.V23.Integral

