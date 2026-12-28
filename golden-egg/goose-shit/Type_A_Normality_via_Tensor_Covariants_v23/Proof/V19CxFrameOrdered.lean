import Proof.V19CxFrameInclusion

/-!
# Ordered charts are scalar extensions of the unmarked Procesi algebras
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct Procesi

abbrev insertAlg (S : Finset (Fin (count n m))) : Algebra (A (bare S)) (A S) :=
  (insertA S).toRingHom.toAlgebra

abbrev markAlg (S : Finset (Fin (count n m))) : Algebra (A (bare S)) (U S) :=
  ((includeBase S).comp (insertA S).toRingHom).toAlgebra

attribute [local instance] insertAlg markAlg

lemma mark_tower (S : Finset (Fin (count n m))) :
    IsScalarTower (A (bare S)) (A S) (U S) := .of_algebraMap_eq fun _ => rfl

attribute [local instance] mark_tower

def extendU (S : Finset (Fin (count n m))) : U (bare S) →ₐ[A (bare S)] U S :=
  { insertU S with commutes' := fun _ => rfl }

abbrev ProcesiPull (S : Finset (Fin (count n m))) :=
  A S ⊗[A (bare S)] U (bare S)

def orderedMap (S : Finset (Fin (count n m))) : ProcesiPull S →ₐ[A S] U S :=
  Algebra.TensorProduct.lift (Algebra.ofId (A S) (U S)) (extendU S) (fun _ _ => mul_comm _ _)

lemma orderedMap_tmul (x : A S) (y : U (bare S)) :
    orderedMap S (x ⊗ₜ[A (bare S)] y) = x • insertU S y := rfl

lemma pulled_span (a : ↥S) (w : ProcesiPull S) :
    ∑ j, normalizedTrace a (insertR n m ((localSep (erasePoints a)).right j))
            (orderedMap S w) ⊗ₜ[A (bare S)]
          onChart (bare S) ((localSep (erasePoints a)).left j) = w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,add_tmul,Finset.sum_add_distrib,hx,hy]
  | tmul r x =>
    simp only [orderedMap_tmul,map_smul,insert_trace,← insertA_eq a]
    conv_rhs => rw [← local_expand (erasePoints a) x,tmul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← smul_tmul,Algebra.smul_def,mul_comm]
      rfl

theorem orderedMap_injective (a : ↥S) : Function.Injective (orderedMap S) := by
  intro u v h
  rw [← pulled_span a u,← pulled_span a v,h]


lemma orderedMap_polynomials (S : Finset (Fin (count n m))) (p : R n m) :
    inc S p ∈ (orderedMap S).range := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact (orderedMap S).range.algebraMap_mem (algebraMap ℂ (A S) c)
  | add _ _ h h' => rw [map_add]; exact add_mem h h'
  | mul_X _ i h =>
    rw [map_mul]
    apply mul_mem h
    rcases i with (j|j)|(j|j)
    · exact (orderedMap S).range.algebraMap_mem (sx S j)
    · exact (orderedMap S).range.algebraMap_mem (sy S j)
    · refine ⟨1 ⊗ₜ[A (bare S)] inc (bare S) (px 0 j),?_⟩
      change orderedMap S (1 ⊗ₜ[A (bare S)] inc (bare S) (px 0 j)) = _
      rw [orderedMap_tmul,one_smul,insertU_inc,insertR_px]
      rfl
    · refine ⟨1 ⊗ₜ[A (bare S)] inc (bare S) (py 0 j),?_⟩
      change orderedMap S (1 ⊗ₜ[A (bare S)] inc (bare S) (py 0 j)) = _
      rw [orderedMap_tmul,one_smul,insertU_inc,insertR_py]
      rfl

theorem orderedMap_surjective (a : ↥S) : Function.Surjective (orderedMap S) := by
  intro x
  change x ∈ (orderedMap S).range
  rw [← local_expand a x]
  exact Subalgebra.sum_mem _ fun j _ =>
    (orderedMap S).range.smul_mem (orderedMap_polynomials S _) _

def orderedEquiv (a : ↥S) : ProcesiPull S ≃ₐ[A S] U S :=
  AlgEquiv.ofBijective (orderedMap S) ⟨orderedMap_injective a,orderedMap_surjective a⟩

theorem orderedEquiv_tmul (a : ↥S) (x : A S) (y : U (bare S)) :
    orderedEquiv a (x ⊗ₜ[A (bare S)] y) = x • insertU S y := rfl

end IsoComm.V19.Hilb.Frame

