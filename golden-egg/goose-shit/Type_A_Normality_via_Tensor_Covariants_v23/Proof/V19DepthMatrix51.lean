import Proof.V19DepthFiber51

/-! # The comparison matrix and its evaluation formula at each ordering -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

open TensorProduct

variable (A : Type*) [CommRing A] [Algebra (R n m) A]

def specialize (e : image (C n m) ≅ image (T n m)) :
    A ⊗[R n m] H (C n m) 0 →ₗ[A] A ⊗[R n m] H (T n m) 0 :=
  LinearMap.baseChange A ((homologyFunctor _ 0).map e.hom).hom

lemma matrix (h : Off n m A) (u : A ⊗[R n m] H (C n m) 0) :
    target A h (specialize A (iso n m) u) = source A h u := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add]
  | tmul a x =>
    funext σ
    change LocalBasis.coords A (tRead n m) (specialize A (iso n m) _) σ =
      LocalBasis.coords A (cRead n m) _ σ
    rw [specialize,LinearMap.baseChange_tmul,LocalBasis.coords_tmul,LocalBasis.coords_tmul]
    exact congrArg (fun F : Orderings m → R n m => a * algebraMap (R n m) A (F σ)) (iso_read x)

def input (h : Off n m A) : Module.Basis (Orderings m) A (A ⊗[R n m] H (C n m) 0) :=
  Module.Basis.ofEquivFun (source A h)

def evalOrdering (h : Off n m A) (v : A ⊗[R n m] H (T n m) 0)
    (f : Orderings m → A) : A :=
  ∑ τ : Orderings m, target A h v τ * f τ

lemma source_input (h : Off n m A) (σ : Orderings m) :
    source A h (input A h σ) = Pi.single σ 1 := by
  unfold input
  rw [Module.Basis.coe_ofEquivFun]
  exact (source A h).apply_symm_apply _

lemma evaluate (h : Off n m A) (σ : Orderings m) (f : Orderings m → A) :
    evalOrdering A h (specialize A (iso n m) (input A h σ)) f = f σ := by
  unfold evalOrdering
  simp only [matrix,source_input]
  rw [Finset.sum_eq_single σ]
  · rw [Pi.single_eq_same,one_mul]
  · intro τ _ hτ
    rw [Pi.single_eq_of_ne hτ,zero_mul]
  · simp

/-- Values of all regular polynomial functions on the ordered orbit. -/
lemma evaluate_regular (h : Off n m A) (σ : Orderings m) (p : R n m) :
    evalOrdering A h (specialize A (iso n m) (input A h σ))
      (fun τ => algebraMap (R n m) A (qPoly τ p)) = algebraMap (R n m) A (qPoly σ p) :=
  evaluate A h σ _

end IsoComm.V19.Hilb.Compare
