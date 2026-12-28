import Proof.V24Bounds

/-! # Terms of an associated complex and their natural operators -/

noncomputable section
namespace IsoComm.V23.Page
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

open V19 V19.Hyper V19.Cx V19.Hilb V19.Hilb.Compare

variable {R : CommRingCat.{0}} (K : Hyper.Complex R)

scoped instance strict : (Affine.sheafify K).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro a ha
  exact (tilde.functor R).map_isZero
    (K.isZero_extend_X ComplexShape.embeddingUpNat a (by
      intro d
      change (d : ℤ) ≠ a
      omega))

def readDegree (d : ℕ) :
    (Affine.sheafify K).X d ≅ tilde (K.X d) :=
  (tilde.functor R).mapIso (K.extendXIso ComplexShape.embeddingUpNat (i:=d) rfl)

lemma readDegree_nat {K L : Hyper.Complex R} (d : ℕ) (f : K ⟶ L) :
    (Affine.onChains f).f d ≫ (readDegree L d).hom =
      (readDegree K d).hom ≫ tilde.map (f.f d) := by
  have h : (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat).f d ≫
      (L.extendXIso ComplexShape.embeddingUpNat (i:=d) rfl).hom =
      (K.extendXIso ComplexShape.embeddingUpNat (i:=d) rfl).hom ≫ f.f d := by
    rw [HomologicalComplex.extendMap_f f ComplexShape.embeddingUpNat (i:=d) (i':=(d:ℤ)) rfl]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have e := congrArg (tilde.functor R).map h
  rw [Functor.map_comp,Functor.map_comp] at e
  exact e

lemma zero_degree {d : ℕ} (h : IsZero (K.X d)) :
    IsZero ((Affine.sheafify K).X d) :=
  ((tilde.functor R).map_isZero h).of_iso (readDegree K d)

abbrev cov (n m : ℕ) := Affine.sheafify (R:=Sheaves.ring n m) (C n m)

lemma term_above (n m d : ℕ) (hd : m < d) : IsZero ((C n m).X d) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  funext c
  have e : c.val.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ c.val
  exact False.elim (hd.not_ge (c.property ▸ e))

scoped instance strict_cov (n m : ℕ) : (cov n m).IsStrictlyLE m := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro a ha
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  exact zero_degree (R:=Sheaves.ring n m) (C n m) (term_above n m d (by omega))

end IsoComm.V23.Page
