import Proof.V19DepthMatrix51
import Proof.V19CovCoherent

/-! # Proposition 5.1. Derived comparison and normalization on ordered points -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

open TensorProduct

/-- In factor k the free vector is indexed by σ⁻¹(k). -/
def tensorLabel (σ : Orderings m) : Choice (∅ : Finset (Fin m)) :=
  ⟨fun k => σ.symm k.val,fun _ _ h => Subtype.ext (σ.symm.injective h)⟩

lemma tensorLabel_complete (σ : Orderings m) : complete (tensorLabel σ) 1 = σ := by
  ext j : 1
  let k : ↥((∅ : Finset (Fin m))ᶜ) := ⟨σ j,by simp⟩
  have h : tensorLabel σ k = j := σ.symm_apply_apply _
  exact (congrArg (complete (tensorLabel σ) 1) h.symm).trans (complete_free _ _ k)

def tensor (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
    (e : Choice (∅ : Finset (Fin m))) : A ⊗[R n m] H (C n m) 0 :=
  input A h (complete e 1)

lemma tensor_evaluation (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
    (σ : Orderings m) (f : Orderings m → A) :
    evalOrdering A h (specialize A (iso n m) (tensor A h (tensorLabel σ))) f = f σ := by
  rw [tensor,tensorLabel_complete]
  exact evaluate A h σ f

end IsoComm.V19.Hilb.Compare

namespace IsoComm.V19.Hilb
open Cx CategoryTheory DerivedCategory Hyper Compare
attribute [local instance] HasDerivedCategory.standard

/-- The comparison applies to every size, including the empty configurations.
Both derived objects have bounded, finitely presented cohomology. The last
clause computes the comparison after any base change avoiding incidence. -/
theorem proposition51 (n m : ℕ) :
    BoundedCoherent (image (covCube n m).complex) m ∧
    BoundedCoherent (image (twist m (Finset.univ : Finset (Fin n))).complex) m ∧
    ∃ e : image (covCube n m).complex ≅ image (twist m (Finset.univ : Finset (Fin n))).complex,
      (homologyFunctor _ 0).map e.hom = (degreeZero n m).hom ∧
      (∀ τ : Orderings m, imageMap (permute n τ).map ≫ e.hom =
        e.hom ≫ imageMap (Cech.cochainMap (inputS Finset.univ τ))) ∧
      (∀ p : R n m, imageMap (multiply p).map ≫ e.hom =
        e.hom ≫ imageMap (Cech.cochainMap (inputQ Finset.univ p))) ∧
      ∀ (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
        (σ : Orderings m) (f : Orderings m → A),
        evalOrdering A h (Compare.specialize A e (Compare.tensor A h (tensorLabel σ))) f = f σ :=
  ⟨cov_coherent n m, (cov_coherent n m).transfer (iso n m), iso n m, iso_zero n m,
    fun τ => iso_action (.inr τ), fun p => iso_action (.inl p),
    fun A _ _ => tensor_evaluation A⟩

end IsoComm.V19.Hilb
