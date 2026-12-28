import Proof.V19CovDimension
import Mathlib.AlgebraicGeometry.Fiber

/-!
# The geometric fibre of the projective projection

This is the dimension formula (4) directly for the reduced geometric
fibre as a scheme. It also holds for arbitrary ground field extensions.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct

variable {n m : ℕ}
variable (k : Type) [Field k] [Algebra (R n m) k]

abbrev overPoint (n m : ℕ) (k : Type) [Field k] [Algebra (R n m) k] :=
  Spec.map (CommRingCat.ofHom (algebraMap (R n m) k))

abbrev geo (n m : ℕ) (k : Type) [Field k] [Algebra (R n m) k] :=
  pullback (overPoint n m k) (pr₂ n m)

abbrev geoCover (n m : ℕ) (k : Type) [Field k] [Algebra (R n m) k] : (geo n m k).OpenCover :=
  (orderedCover n m).pullback₁ (pullback.snd (overPoint n m k) (pr₂ n m))

def geoIso (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    (geoCover n m k).X (Opposite.op ⟨S,hS⟩) ≅ Spec (.of (k ⊗[R n m] U S)) :=
  pullbackLeftPullbackSndIso (overPoint n m k) (pr₂ n m) (orderedMap S hS) ≪≫
    pullback.congrHom rfl (orderedMap_pr₂ S hS) ≪≫ pullbackSpecIso (R n m) k (U S)

theorem dimension_geo (n m : ℕ) (k : Type) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
    [IsScalarTower ℂ (R n m) k] :
    topologicalKrullDim (geo n m k) = (↑(Lower.config n m k).pfiber : WithBot ℕ∞) := by
  rw [dimension_cover (geoCover n m k)]
  apply le_antisymm
  · apply iSup_le
    intro i
    let j : Patch (count n m) := Opposite.unop i
    exact le_trans (dimension_spec (geoIso k j.val j.property)).le (Lower.upper k j.val)
  · obtain ⟨i,hi⟩ := Lower.lower n m k
    let j : Patch (count n m) := ⟨{i},Finset.singleton_nonempty i⟩
    exact le_iSup_of_le (Opposite.op j)
      (hi.trans (dimension_spec (geoIso k j.val j.property)).ge)

theorem dimension_reduced_geo (n m : ℕ) (k : Type) [Field k] [Algebra ℂ k]
    [Algebra (R n m) k] [IsScalarTower ℂ (R n m) k] :
    topologicalKrullDim (geo n m k).nilradical.subscheme =
      (↑(Lower.config n m k).pfiber : WithBot ℕ∞) := by
  rw [dimension_reduction,dimension_geo]

variable (P : Ideal (R n m)) [P.IsPrime]

theorem dimension_at_prime (k : Type) [Field k] [Algebra ℂ k] [Algebra P.ResidueField k]
    [Algebra (R n m) k] [IsScalarTower (R n m) P.ResidueField k] [IsScalarTower ℂ (R n m) k] :
    topologicalKrullDim (geo n m k).nilradical.subscheme =
      (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  rw [dimension_reduced_geo,Stratum.pfiber,Lower.card_at_prime P]
  rfl

end IsoComm.V19.Hilb.Glued
