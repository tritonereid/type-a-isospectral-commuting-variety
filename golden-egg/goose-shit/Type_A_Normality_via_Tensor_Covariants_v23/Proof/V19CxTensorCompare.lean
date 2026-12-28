import Proof.V19CxModelDerived
import Proof.V19CxTensorMap
import Proof.V19DepthProposition51

/-!
# Proposition 5.1 in literal exterior tensor coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ}


open Cx Cech CategoryTheory DerivedCategory Hyper Compare
attribute [local instance] HasDerivedCategory.standard

abbrev model5 (n m : ℕ) := twistModel m (Finset.univ : Finset (Fin n))

def compareTensor (n m : ℕ) :
    image (C n m) ≅ image (model5 n m).complex :=
  Compare.iso n m ≪≫ (model5 n m).derived.symm

theorem compareTensor_zero (n m : ℕ) :
    (homologyFunctor _ 0).map ((compareTensor n m).hom ≫ (model5 n m).derived.hom) =
      (degreeZero n m).hom := by
  rw [compareTensor,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact Compare.iso_zero n m

theorem compareTensor_S (n : ℕ) (τ : Orderings m) :
    imageMap (permute n τ).map ≫ (compareTensor n m).hom =
      (compareTensor n m).hom ≫ imageMap ((model5 n m).chainEnd (inputS Finset.univ τ)) :=
  (model5 n m).comparison_action (inputS Finset.univ τ) (Compare.iso n m) _
    (Compare.iso_action (.inr τ))

theorem compareTensor_Q (p : R n m) :
    imageMap (Cx.multiply p).map ≫ (compareTensor n m).hom =
      (compareTensor n m).hom ≫ imageMap ((model5 n m).chainEnd (inputQ Finset.univ p)) :=
  (model5 n m).comparison_action (inputQ Finset.univ p) (Compare.iso n m) _
    (Compare.iso_action (.inl p))

lemma compareTensor_evaluation (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
    (σ : Orderings m) (f : Orderings m → A) :
    evalOrdering A h (Compare.specialize A (compareTensor n m ≪≫ (model5 n m).derived)
      (Compare.tensor A h (tensorLabel σ))) f = f σ := by
  have he : compareTensor n m ≪≫ (model5 n m).derived = Compare.iso n m := by
    ext
    simp [compareTensor]
  rw [he]
  exact tensor_evaluation A h σ f

/-- The cochain endomorphisms in this statement act only on the dual
factor, by tensorS_apply and tensorQ_apply. -/
theorem tensorProposition51 (n m : ℕ) :
    BoundedCoherent (image (C n m)) m ∧
    BoundedCoherent (image (model5 n m).complex) m ∧
    ∃ e : image (C n m) ≅ image (model5 n m).complex,
      (homologyFunctor _ 0).map (e.hom ≫ (model5 n m).derived.hom) =
        (degreeZero n m).hom ∧
      (∀ τ : Orderings m, imageMap (permute n τ).map ≫ e.hom =
        e.hom ≫ imageMap ((model5 n m).chainEnd (inputS Finset.univ τ))) ∧
      (∀ p : R n m, imageMap (Cx.multiply p).map ≫ e.hom =
        e.hom ≫ imageMap ((model5 n m).chainEnd (inputQ Finset.univ p))) ∧
      ∀ (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
        (σ : Orderings m) (f : Orderings m → A),
        evalOrdering A h (Compare.specialize A (e ≪≫ (model5 n m).derived)
          (Compare.tensor A h (tensorLabel σ))) f = f σ :=
  ⟨cov_coherent n m, (cov_coherent n m).transfer (compareTensor n m), compareTensor n m,
    compareTensor_zero n m,compareTensor_S n,compareTensor_Q,fun A _ _ => compareTensor_evaluation A⟩

end IsoComm.V19.Hilb.External

