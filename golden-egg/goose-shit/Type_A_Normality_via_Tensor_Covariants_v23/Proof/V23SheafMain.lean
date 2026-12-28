import Proof.V23Sheaves

/-!
# The comparison on the actual affine scheme

The right hand sides of (5) and (6) use the alternating affine Čech
models with exterior tensors. The objects in this file belong to the
derived category of sheaves of modules on the spectrum. Their boundedness
and finite presentation are properties of their cohomology sheaves.
-/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 65000
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}


/-- Lemma 3.6 as isomorphisms in the derived category of sheaves. -/
theorem lemma36 (n m : ℕ) [NeZero n] :
    Nonempty (object (tensorFixedComplex m (Finset.univ : Finset (Fin n))) ≅
      object (model6 n m).complex) ∧
    Nonempty (object (fixedCube n m).complex ≅ object (model6Swap n m)) ∧
    Affine.coherent (R := ring n m) (object (model6 n m).complex) m ∧
    Affine.coherent (R := ring n m) (object (model6Swap n m)) m := by
  obtain ⟨⟨e⟩,⟨e'⟩,hp,hq⟩ := tensorLemma36 n m
  exact ⟨⟨Affine.sendIso (R := ring n m) e⟩,⟨Affine.sendIso (R := ring n m) e'⟩,
    Affine.transfer (R := ring n m) _ hp,Affine.transfer (R := ring n m) _ hq⟩

/-- Proposition 5.1 with the two commuting comparison squares and the
specified value after restriction to distinct ordered points. The last
identity works over every scalar extension avoiding mixed incidence. -/
theorem proposition51 (n m : ℕ) :
    Affine.coherent (R := ring n m) (covariants n m) m ∧
    Affine.coherent (R := ring n m) (formula n m) m ∧
    ∃ e : covariants n m ≅ formula n m,
      (∀ τ : Orderings m, operator (permute n τ).map ≫ e.hom =
        e.hom ≫ operator ((model5 n m).chainEnd (inputS Finset.univ τ))) ∧
      (∀ p : R n m, operator (Cx.multiply p).map ≫ e.hom =
        e.hom ≫ operator ((model5 n m).chainEnd (inputQ Finset.univ p))) ∧
      ∀ (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
        (σ : Orderings m) (f : Orderings m → A),
        evalOrdering A h (specialize A e (Compare.tensor A h (tensorLabel σ))) f = f σ :=
  ⟨Affine.transfer (R := ring n m) _ (cov_coherent n m),
    Affine.transfer (R := ring n m) _ ((cov_coherent n m).transfer (compareTensor n m)),
    comparison n m,compare_S n,compare_Q,fun A _ _ => evaluation A⟩

end IsoComm.V23.Sheaves
