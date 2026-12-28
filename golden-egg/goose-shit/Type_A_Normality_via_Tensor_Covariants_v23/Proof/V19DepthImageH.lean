import Proof.V19DepthPostCompare

/-! # Cohomology of a nonnegative complex as a derived object -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {K L : Complex R}

abbrev H (K : Complex R) (i : ℕ) : ModuleCat.{0} R :=
  (homologyFunctor _ (i : ℤ)).obj (image K)

abbrev Hmap (f : K ⟶ L) (i : ℕ) : H K i ⟶ H L i :=
  (homologyFunctor _ (i : ℤ)).map (imageMap f)

def homologyIso (K : Complex R) (i : ℕ) : H K i ≅ K.homology i :=
  (homologyFunctorFactors _ (i : ℤ)).app (K.extend ComplexShape.embeddingUpNat) ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat (show ComplexShape.embeddingUpNat.f i = i from rfl)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] lemma homologyIso_natural (f : K ⟶ L) (i : ℕ) :
    Hmap f i ≫ (homologyIso L i).hom =
      (homologyIso K i).hom ≫ HomologicalComplex.homologyMap f i := by
  simp only [Hmap,imageMap,homologyIso,Iso.trans_hom,Iso.app_hom,Category.assoc,
    homologyFunctorFactors_hom_naturality_assoc,HomologicalComplex.extendHomologyIso_hom_naturality]

instance ge_image (K : Complex R) : (image K).IsGE 0 := by
  unfold image
  infer_instance

lemma le_image (K : Complex R) (d : ℕ) (h : ∀ i : ℕ, d < i → IsZero (K.X i)) :
    (image K).IsLE d := by
  have : CochainComplex.IsStrictlyLE (K.extend ComplexShape.embeddingUpNat) d := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have hi' : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg (by omega)
    exact (h i.toNat (by omega)).of_iso (K.extendXIso ComplexShape.embeddingUpNat hi')
  unfold image
  infer_instance

end IsoComm.V19.Hyper
