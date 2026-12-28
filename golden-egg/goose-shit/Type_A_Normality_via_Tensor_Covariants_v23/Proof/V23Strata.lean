import Proof.V23Distinct
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Scheme structure on the diagonal strata in §4 -/

noncomputable section
namespace IsoComm.V23.Parts
open V19 V19.Stratum V19.Cx Coloring MvPolynomial
open CategoryTheory AlgebraicGeometry
open scoped Classical
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev space (n m : ℕ) := Spec (.of (TestPoly n m))

def U (n m r : ℕ) : (space n m).Opens :=
  ⟨filtration n m r,open_filtration _ _ _⟩

def diagonalMap : Spec (.of (PlaneRing s)) ⟶ space n m :=
  Spec.map (CommRingCat.ofHom (select s).toRingHom)

instance diagonal_closed : IsClosedImmersion (diagonalMap s) :=
  IsClosedImmersion.spec_of_surjective _ (rename_surjective _ (coords_onto s))

def openPart : (Spec (.of (PlaneRing s))).Opens :=
  diagonalMap s ⁻¹ᵁ U n m s.rank

theorem openPart_iff (P : PrimeSpectrum (PlaneRing s)) :
    P ∈ openPart s ↔ Function.Injective (value s P) := by
  change embed s P ∈ filtration n m s.rank ↔ _
  rw [← distinct,s.locus_eq,Set.mem_inter_iff,and_iff_left (embed_closed s P)]

def inclusion : (openPart s).toScheme ⟶ (U n m s.rank).toScheme :=
  diagonalMap s ∣_ U n m s.rank

instance closed : IsClosedImmersion (inclusion s) := by
  exact IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) (diagonal_closed s) _

abbrev scalar : Spec (.of (PlaneRing s)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (PlaneRing s)))

instance smooth_plane : AlgebraicGeometry.Smooth (scalar s) := by
  apply (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℂ (PlaneRing s) from {})

theorem remark42 :
    AlgebraicGeometry.Smooth ((openPart s).ι ≫ scalar s) ∧
    s.diagonal.height = ↑(2 * s.rank) ∧ IsClosedImmersion (inclusion s) ∧
    (∀ P : PrimeSpectrum (PlaneRing s),
      P ∈ openPart s ↔ Function.Injective (value s P)) :=
  ⟨inferInstance,s.codimension,inferInstance,openPart_iff s⟩

theorem layer (n m r : ℕ) :
    filtration n m (r+1) \ filtration n m r =
      ⋃ x : {p : PrimeSpectrum (TestPoly n m) | (PrimeStratum p.asIdeal).rank = r+1},
        (PrimeStratum x.val.asIdeal).locus := by
  ext p
  change ((PrimeStratum p.asIdeal).rank ≤ r+1 ∧ ¬(PrimeStratum p.asIdeal).rank ≤ r) ↔ _
  rw [Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨⟨p,show (PrimeStratum p.asIdeal).rank = r+1 by omega⟩,prime_mem p⟩
  · rintro ⟨x,h⟩
    change (PrimeStratum p.asIdeal).diagonal = (PrimeStratum x.val.asIdeal).diagonal at h
    have h' := (PrimeStratum p.asIdeal).rank_mono h.le
    have h'' := (PrimeStratum x.val.asIdeal).rank_mono h.ge
    have : (PrimeStratum x.val.asIdeal).rank = r+1 := x.property
    omega

end IsoComm.V23.Parts
