import Proof.V19CxFactors
import Proof.V19CovActions
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic

/-!
# The tensor summands of Lemma 2.4

Extension of scalars from the eigenvalue ring to the polynomial ring
in the remaining output positions preserves the injection into the
coefficient table. We identify all matrices of this extension via
their tensor entries.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov TensorProduct
open scoped TensorProduct

abbrev TensorPart (n : ℕ) (D : Finset (Fin m)) :=
  Free n D ⊗[Coeff n] cov n D.card

abbrev Expanded (n : ℕ) (D : Finset (Fin m)) :=
  Choice D → TensorPart n D

def expose (n : ℕ) (D : Finset (Fin m)) :
    (Free n D ⊗[Coeff n] Entries n D.card) ≃ₗ[Free n D]
      (Word n D.card → Word n D.card → Free n D) :=
  (TensorProduct.piRight (Coeff n) (Free n D) (Free n D)
    (fun _ : Word n D.card => Word n D.card → Coeff n)).trans
    (LinearEquiv.piCongrRight (fun _ =>
      TensorProduct.piScalarRight (Coeff n) (Free n D) (Free n D) (Word n D.card)))

def tensorEntry (n : ℕ) (D : Finset (Fin m)) :
    TensorPart n D →ₗ[Free n D] (Word n D.card → Word n D.card → Free n D) :=
  (expose n D).toLinearMap.comp ((cov n D.card).subtype.baseChange (Free n D))

theorem tensorEntry_injective (n : ℕ) (D : Finset (Fin m)) :
    Function.Injective (tensorEntry n D) := by
  refine (expose n D).injective.comp ?_
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := Free n D) (cov n D.card).subtype (cov n D.card).subtype_injective

lemma tensorEntry_tmul (f : Free n D) (T : cov n D.card) (r s : Word n D.card) :
    tensorEntry n D (f ⊗ₜ[Coeff n] T) r s = f * C (T.val r s) := by
  simp [tensorEntry,expose,smul_eq_C_mul,mul_comm]

def graphCov (σ : Orderings D.card) (H : TestPoly n D.card) : cov n D.card :=
  ⟨graph σ H,graph_mem σ H⟩

def fragment (e : Choice D) (σ : Orderings D.card) (f : Free n D) (H : TestPoly n D.card) :
    Expanded n D :=
  Pi.single e (f ⊗ₜ[Coeff n] graphCov (D := D) σ H)

lemma tensorEntry_fragment (e e' : Choice D) (σ : Orderings D.card)
    (f : Free n D) (H : TestPoly n D.card) (r s : Word n D.card) :
    tensorEntry n D (fragment e' σ f H e) r s =
      if e = e' ∧ s = r ∘ σ then f * C (pull r H) else 0 := by
  by_cases he : e = e'
  · subst e'
    rw [fragment,Pi.single_eq_same,tensorEntry_tmul]
    by_cases hs : s = r ∘ σ <;> simp [graphCov,graph,hs]
  · simp [fragment,he]

lemma covPart_induction {d : ℕ} (hg : generated n d) {P : cov n d → Prop}
    (base : ∀ (σ : Orderings d) (H : TestPoly n d), P ⟨graph σ H,graph_mem σ H⟩)
    (add : ∀ A B, P A → P B → P (A+B)) (T : cov n d) : P T := by
  let Q (A : Entries n d) := ∃ hA : A ∈ cov n d, P ⟨A,hA⟩
  have hQ : Q T.val := by
    refine hg (P := Q) (fun σ H => ⟨graph_mem σ H,base σ H⟩) ?_ T.property
    rintro A B ⟨hA,pA⟩ ⟨hB,pB⟩
    exact ⟨(cov n d).add_mem hA hB,add ⟨A,hA⟩ ⟨B,hB⟩ pA pB⟩
  exact hQ.choose_spec

theorem tensorPart_induction (hg : generated n D.card) {P : TensorPart n D → Prop}
    (base : ∀ (σ : Orderings D.card) (f : Free n D) (H : TestPoly n D.card),
      P (f ⊗ₜ[Coeff n] graphCov (D := D) σ H))
    (add : ∀ A B, P A → P B → P (A+B)) (T : TensorPart n D) : P T := by
  induction T using TensorProduct.inductionOn with
  | add A B hA hB => exact add _ _ hA hB
  | tmul f T =>
    refine covPart_induction hg (P := fun T => P (f ⊗ₜ[Coeff n] T))
      (fun σ H => base σ f H) ?_ T
    intro A B hA hB
    rw [tmul_add]
    exact add _ _ hA hB

end IsoComm.V19.Cx
