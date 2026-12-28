import Proof.V19CxBalanceUnit

/-! # Extension from nonnegative to integer degrees commutes with additive functors -/
noncomputable section
namespace IsoComm.V23.Affine

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ComplexShape (embeddingUpNat)

universe u v w z
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{z} D]
  [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
  (K : CochainComplex C ℕ)

abbrev mapped (K : CochainComplex C ℕ) := (F.mapHomologicalComplex _).obj K

private lemma neg_zero (i : ℕ) : IsZero ((K.extend embeddingUpNat).X (.negSucc i)) :=
  K.isZero_extend_X _ _ fun j h => by change Int.ofNat j = Int.negSucc i at h; cases h

private def extendAt (i : ℤ) :
    ((mapped F K).extend embeddingUpNat).X i ≅ F.obj ((K.extend embeddingUpNat).X i) :=
  match i with
  | .ofNat j =>
    (mapped F K).extendXIso embeddingUpNat (i := j) rfl ≪≫
      F.mapIso (K.extendXIso embeddingUpNat (i := j) rfl).symm
  | .negSucc j =>
    (neg_zero (mapped F K) j).iso (F.map_isZero (neg_zero K j))

def extendIso :
    (mapped F K).extend embeddingUpNat ≅
      (F.mapHomologicalComplex _).obj (K.extend embeddingUpNat) :=
  Hom.isoOfComponents (extendAt F K) (by
    intro i j _
    cases i with
    | negSucc i => exact (neg_zero (mapped F K) i).eq_of_src _ _
    | ofNat i =>
      cases j with
      | negSucc j => exact (F.map_isZero (neg_zero K j)).eq_of_tgt _ _
      | ofNat j =>
        change (extendAt F K _).hom ≫ F.map ((K.extend _).d _ _) = _
        rw [extend_d_eq K embeddingUpNat (i := i) (j := j) (i' := .ofNat i) (j' := .ofNat j) rfl rfl,
          extend_d_eq (mapped F K) embeddingUpNat (i := i) (j := j) (i' := .ofNat i) (j' := .ofNat j) rfl rfl]
        simp [extendAt, mapped])

variable {K L : CochainComplex C ℕ}

lemma extendIso_natural (f : K ⟶ L) :
    CommSq (extendMap ((F.mapHomologicalComplex _).map f) embeddingUpNat)
      (extendIso F K).hom (extendIso F L).hom
      ((F.mapHomologicalComplex _).map (extendMap f embeddingUpNat)) := by
  constructor
  ext i : 1
  cases i with
  | negSucc i => exact (neg_zero (mapped F K) i).eq_of_src _ _
  | ofNat i =>
    change (extendMap _ _).f _ ≫ (extendAt F L _).hom =
      (extendAt F K _).hom ≫ F.map ((extendMap f _).f _)
    rw [extendMap_f _ embeddingUpNat (i := i) (i' := .ofNat i) rfl, extendMap_f f embeddingUpNat (i := i) (i' := .ofNat i) rfl]
    simp [extendAt, mapped]

end IsoComm.V23.Affine
