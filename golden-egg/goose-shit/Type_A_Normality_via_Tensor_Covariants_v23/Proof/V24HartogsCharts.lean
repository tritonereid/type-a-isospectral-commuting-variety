import Proof.V24HartogsNeighborhood
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-!
# Affine normal domain charts on locally Noetherian normal schemes

Normality means that every local ring is an integrally closed domain.
There is no global irreducibility assumption. On each affine open we shrink
once more, using the kernel of the map to the stalk, to get a domain.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {X Y : Scheme.{u}}
/-- Normality in terms of all stalks of the structure sheaf. -/
def Normal (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

lemma Normal.of_open (h : Normal Y) (f : X ⟶ Y) [IsOpenImmersion f] : Normal X := by
  intro x
  obtain ⟨hd, hn⟩ := h (f x)
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨e.symm.injective.isDomain e.symm, IsIntegrallyClosed.of_equiv e⟩

lemma Normal.affine {R : CommRingCat.{u}} [IsDomain R] (h : Normal (Spec R)) :
    IsIntegrallyClosed R := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro P _ hP
  let p : Spec R := ⟨P, inferInstance⟩
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) P :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hclosed := (h p).2
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv P.primeCompl ((Spec R).presheaf.stalk p)
      (Localization.AtPrime P)).toRingEquiv

lemma Normal.domain_away {R : CommRingCat.{u}} [IsNoetherianRing R]
    (h : Normal (Spec R)) (p : Spec R) :
    ∃ s : R, s ∉ p.asIdeal ∧ IsDomain (Localization.Away s) := by
  let : Algebra R ((Spec R).presheaf.stalk p) := StructureSheaf.stalkAlgebra R p
  have hp : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R p
  have hd := (h p).1
  exact domain_neighborhood p.asIdeal ((Spec R).presheaf.stalk p)

/-- The open images of spectra of Noetherian normal domains form a basis. -/
theorem Normal.chart [IsLocallyNoetherian X] (h : Normal X)
    {W : X.Opens} {x : X} (hx : x ∈ W) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ X), IsOpenImmersion j ∧
      IsNoetherianRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
      x ∈ Set.range j ∧ Set.range j ⊆ W := by
  obtain ⟨R, i, hi, ⟨p, rfl⟩, hW⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  have hn : IsNoetherianRing R :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion i)
  obtain ⟨s, hs, hd⟩ := (h.of_open i).domain_away p
  let T := CommRingCat.of (Localization.Away s)
  let j : Spec T ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s))) ≫ i
  have hj : IsOpenImmersion j := by unfold j T; infer_instance
  have hT : IsDomain T := hd
  refine ⟨T, j, hj, isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j),
    hT, (h.of_open j).affine, ?_⟩
  unfold j
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  erw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
  exact ⟨⟨p, hs, rfl⟩, (Set.image_subset_range _ _).trans hW⟩

end IsoComm.V23.Hartogs
