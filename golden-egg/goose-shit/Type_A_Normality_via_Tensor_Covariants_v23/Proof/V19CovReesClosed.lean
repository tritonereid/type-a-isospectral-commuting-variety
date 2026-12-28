import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# A surjective homogeneous presentation induces a closed immersion

On every positive homogeneous open, the induced homomorphism between
the degree-zero localizations is still surjective. Closed immersions
can be checked on these affine opens of the target.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Graded
open scoped Classical
variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f)
    (hi : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)

include hf in
lemma away_surjective {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) :
    Function.Surjective (Away.map f s) := by
  intro z
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective ℬ (f.map_mem hs) z
  obtain ⟨y,rfl⟩ := hf x
  let a := DirectSum.decompose 𝒜 y (n • d)
  have h : f a.val = f y := (f.map_directSumDecompose).trans
    (DirectSum.decompose_of_mem_same ℬ hx)
  refine ⟨Away.mk 𝒜 hs n a.val a.property,?_⟩
  rw [Away.map_mk]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk,Away.val_mk,h]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma restrict_map {d : ℕ} (hd : 0 < d) (s : A) (hs : s ∈ 𝒜 d) :
    (Proj.map f hi ∣_ Proj.basicOpen 𝒜 s) =
      (Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hd).hom ≫
        Spec.map (CommRingCat.ofHom (Away.map f s)) ≫ (Proj.basicOpenIsoSpec 𝒜 s hs hd).inv := by
  apply (cancel_mono (Proj.basicOpen 𝒜 s).ι).mp
  rw [morphismRestrict_ι,Category.assoc,Category.assoc]
  apply (cancel_epi (Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hd).inv).mp
  rw [Iso.inv_hom_id_assoc,← Category.assoc]
  exact Proj.awayι_comp_map f hi hd s hs

include hf in
theorem closed_map : IsClosedImmersion (Proj.map f hi) := by
  let U : (Σ i : PNat, 𝒜 i) → (Proj 𝒜).Opens := fun i => Proj.basicOpen 𝒜 i.2.val
  have hU : iSup U = ⊤ := by
    refine Eq.trans ?_ (Proj.affineOpenCover 𝒜).openCover.iSup_opensRange
    exact iSup_congr fun i => (Proj.opensRange_awayι 𝒜 i.2.val i.2.property i.1.property).symm
  apply IsZariskiLocalAtTarget.of_iSup_eq_top U hU
  intro i
  rw [restrict_map f hi i.1.property i.2.val i.2.property]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map f i.2.val))) :=
    IsClosedImmersion.spec_of_surjective _ (away_surjective f hf i.2.property)
  exact IsClosedImmersion.comp (Proj.basicOpenIsoSpec ℬ (f i.2.val)
    (f.map_mem i.2.property) i.1.property).hom
    (Spec.map (CommRingCat.ofHom (Away.map f i.2.val)) ≫
      (Proj.basicOpenIsoSpec 𝒜 i.2.val i.2.property i.1.property).inv)

end IsoComm.V19.Hilb.Rees
