import Proof.V23Diagonal
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Distinct points on a diagonal and the open filtration -/

noncomputable section
namespace IsoComm.V23.Parts
open V19 V19.Stratum V19.Cx Coloring MvPolynomial
open PrimeSpectrum
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

def value (P : PrimeSpectrum (PlaneRing s)) (i : Part s) :
    (PlaneRing s ⧸ P.asIdeal) × (PlaneRing s ⧸ P.asIdeal) :=
  (Ideal.Quotient.mk _ (X (.inl i)),Ideal.Quotient.mk _ (X (.inr i)))

def embed : PrimeSpectrum (PlaneRing s) → PrimeSpectrum (TestPoly n m) :=
  comap (select s).toRingHom

lemma label_eq (P : PrimeSpectrum (PlaneRing s)) (a b : Label n m) :
    (PrimeStratum (embed s P).asIdeal).label a = (PrimeStratum (embed s P).asIdeal).label b ↔
      value s P (block s a) = value s P (block s b) := by
  rw [label_residue,label_residue,residue,residue,Prod.mk.injEq,value,value,Prod.mk.injEq]
  erw [Ideal.Quotient.eq,Ideal.Quotient.eq,Ideal.Quotient.eq,Ideal.Quotient.eq]
  change (rename (coords s) (X (varX a) - X (varX b) : TestPoly n m) ∈ P.asIdeal ∧
    rename (coords s) (X (varY a) - X (varY b) : TestPoly n m) ∈ P.asIdeal) ↔ _
  rw [map_sub,map_sub,rename_X,rename_X,rename_X,rename_X,coords_x,coords_x,coords_y,coords_y]

/-- The induced open inside the product of planes is exactly the
configuration of pairwise distinct points, tested at arbitrary primes. -/
theorem distinct (P : PrimeSpectrum (PlaneRing s)) :
    embed s P ∈ s.locus ↔ Function.Injective (value s P) := by
  rw [mem_locus]
  simp only [label_eq]
  refine ⟨fun h i j e => ?_,fun h a b => ?_⟩
  · obtain ⟨a,rfl⟩ := block_onto s i
    obtain ⟨b,rfl⟩ := block_onto s j
    exact Subtype.ext ((h a b).mp e)
  · exact ⟨fun h' => congrArg Subtype.val (h h'),fun e => congrArg _ (Subtype.ext e)⟩

lemma embed_closed (P : PrimeSpectrum (PlaneRing s)) :
    embed s P ∈ zeroLocus (s.diagonal : Set (TestPoly n m)) := by
  change s.diagonal ≤ Ideal.comap (select s).toRingHom P.asIdeal
  rw [ker_select]
  intro f hf
  show select s f ∈ P.asIdeal
  rw [show select s f = 0 from hf]
  exact P.asIdeal.zero_mem

theorem open_distinct :
    IsOpen {P : PrimeSpectrum (PlaneRing s) | Function.Injective (value s P)} := by
  have he : {P : PrimeSpectrum (PlaneRing s) | Function.Injective (value s P)} =
      embed s ⁻¹' filtration n m s.rank := by
    ext P
    change Function.Injective (value s P) ↔ embed s P ∈ filtration n m s.rank
    rw [← distinct,s.locus_eq,Set.mem_inter_iff,and_iff_left (embed_closed s P)]
  rw [he]
  exact (open_filtration _ _ _).preimage (continuous_comap _)

end IsoComm.V23.Parts
