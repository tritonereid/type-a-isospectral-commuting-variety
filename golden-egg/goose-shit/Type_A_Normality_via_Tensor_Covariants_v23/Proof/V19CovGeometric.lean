import Proof.V19CovLower

/-!
# Dimension of the reduced fibers over arbitrary primes

The geometric extension may be any field containing the residue field.
In particular the formula applies over its algebraic closure.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open scoped Classical TensorProduct
variable {n m : ℕ}
variable (P : Ideal (R n m)) [P.IsPrime]

lemma Lower.card_at_prime (k : Type) [Field k] [Algebra P.ResidueField k] [Algebra (R n m) k]
    [IsScalarTower (R n m) P.ResidueField k] :
    (config n m k).ps.card = (PrimeStratum P).ps.card := by
  let f : (R n m ⧸ P) → k :=
    fun z => algebraMap P.ResidueField k (algebraMap (R n m ⧸ P) P.ResidueField z)
  let g : (R n m ⧸ P) × (R n m ⧸ P) → k × k := fun z => (f z.1,f z.2)
  have hf : Function.Injective f := (algebraMap P.ResidueField k).injective.comp
    P.injective_algebraMap_quotient_residueField
  have hg : Function.Injective g := fun _ _ h => Prod.ext
    (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))
  have he : (config n m k).p = g ∘ (PrimeStratum P).p := by
    funext i
    change (algebraMap (R n m) k (px n i),algebraMap (R n m) k (py n i)) = _
    rw [IsScalarTower.algebraMap_apply (R n m) P.ResidueField k,
      IsScalarTower.algebraMap_apply (R n m) P.ResidueField k]
    rfl
  rw [Stratum.ps,he,← Finset.image_image,Finset.card_image_of_injective _ hg]
  rfl

theorem geometric_dim_at_prime (k : Type) [Field k] [Algebra ℂ k] [Algebra P.ResidueField k]
    [Algebra (R n m) k] [IsScalarTower (R n m) P.ResidueField k] [IsScalarTower ℂ (R n m) k] :
    (⨆ i : Fin (count n m), ringKrullDim
      ((k ⊗[R n m] ↥(ordered n m {i})) ⧸ nilradical (k ⊗[R n m] ↥(ordered n m {i})))) =
        (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  rw [geometric_dim,Stratum.pfiber,Lower.card_at_prime P]
  rfl

theorem fiber_dim_eq :
    (⨆ i : Fin (count n m), ringKrullDim (P.Fiber (ordered n m {i}))) =
      (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  have h := geometric_dim_at_prime P P.ResidueField
  simp only [Lower.reduced_dim] at h
  exact h

theorem fiber_dim_achieved : ∃ i : Fin (count n m),
    ringKrullDim (P.Fiber (ordered n m {i})) = (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  obtain ⟨i,hi⟩ := Lower.lower n m P.ResidueField
  rw [Stratum.pfiber,Lower.card_at_prime P] at hi
  exact ⟨i,le_antisymm (fiber_dim_all P _) hi⟩

end IsoComm.V19.Hilb
