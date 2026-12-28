import Proof.V19DepthImageH

/-! # The degree-zero cohomology and the first kernel -/

noncomputable section
namespace IsoComm.V19.Hyper
open CategoryTheory CategoryTheory.Limits DerivedCategory
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {K L : Complex R}

lemma zero_π (K : Complex R) : IsIso (K.homologyπ 0) :=
  K.isIso_homologyπ 0 0 (by simp) (K.shape _ _ (by simp))

def zeroCyclesIso (K : Complex R) : H K 0 ≅ K.cycles 0 := by
  have := zero_π K
  exact homologyIso K 0 ≪≫ (asIso (K.homologyπ 0)).symm

lemma zeroCycles_natural (f : K ⟶ L) :
    Hmap f 0 ≫ (zeroCyclesIso L).hom =
      (zeroCyclesIso K).hom ≫ HomologicalComplex.cyclesMap f 0 := by
  have := zero_π K
  have := zero_π L
  rw [← cancel_mono (L.homologyπ 0)]
  simp only [zeroCyclesIso,Iso.trans_hom,Iso.symm_hom,asIso_inv,Category.assoc,
    IsIso.inv_hom_id,Category.comp_id,← HomologicalComplex.homologyπ_naturality,
    IsIso.inv_hom_id_assoc,homologyIso_natural]

abbrev Ker (K : Complex R) := LinearMap.ker (K.d 0 1).hom

def kerCycles (K : Complex R) : K.cycles 0 ≅ ModuleCat.of R (Ker K) :=
  (K.cyclesIsKernel 0 1 (by simp)).conePointUniqueUpToIso (ModuleCat.kernelIsLimit (K.d 0 1))

lemma kerCycles_hom (K : Complex R) :
    (kerCycles K).hom ≫ ModuleCat.ofHom (Ker K).subtype = K.iCycles 0 :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

def zeroIso (K : Complex R) : H K 0 ≅ ModuleCat.of R (Ker K) :=
  zeroCyclesIso K ≪≫ kerCycles K

set_option backward.isDefEq.respectTransparency false in
lemma zeroIso_natural (f : K ⟶ L) :
    Hmap f 0 ≫ (zeroIso L).hom ≫ ModuleCat.ofHom (Ker L).subtype =
      (zeroIso K).hom ≫ ModuleCat.ofHom (Ker K).subtype ≫ f.f 0 := by
  simp only [zeroIso,Iso.trans_hom,Category.assoc,kerCycles_hom,← Category.assoc (kerCycles K).hom,
    ← Category.assoc (Hmap f 0),zeroCycles_natural,HomologicalComplex.cyclesMap_i]

lemma zeroIso_apply (f : K ⟶ L) (x : H K 0) :
    ((zeroIso L).hom (Hmap f 0 x)).val = f.f 0 ((zeroIso K).hom x).val :=
  congrArg (fun v : H K 0 ⟶ L.X 0 => v x) (zeroIso_natural f)

end IsoComm.V19.Hyper
