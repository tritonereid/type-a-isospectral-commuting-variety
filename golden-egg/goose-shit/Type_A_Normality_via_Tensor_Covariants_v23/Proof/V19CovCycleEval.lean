import Proof.V19CovCycleBasis

/-!
# Evaluation at the ordered points factors through the universal quotient
-/

noncomputable section
namespace IsoComm.V19.Hilb.Cycle
open Matrix Smooth Hilb.Frame
open Interpolation (box mat coeff values)
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {k : Type*} [Field k] [Algebra ℂ k]
    (a : ↥S) (f : A S →ₐ[ℂ] k) (g : U S →ₐ[ℂ] k) (hg : ∀ x, g (includeBase S x) = f x)

def rawEval (i : Fin m) : Plane k →ₐ[k] k :=
  MvPolynomial.aeval ![g (xp S i),g (yp S i)]

lemma rawEval_mon (i : Fin m) (p q : ℕ) :
    rawEval g i (mon p q) = g (values S p q i) := by
  simp only [rawEval,mon,map_mul,map_pow,MvPolynomial.aeval_X,values]
  rfl

include hg in
lemma eval_normal (i : Fin m) (p : Plane k) :
    rawEval g i p = ∑ j, g (mat a i j) * (fromHom a f).normal p j := by
  induction p using plane_induction with
  | h p q =>
    rw [Data.normal_mon,rawEval_mon,← Interpolation.sum_coeff a,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,fromHom_col,← hg]
    rfl
  | a p q hp hq => simp only [map_add,hp,hq,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  | s r p hp =>
    simp only [map_smul,hp,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hg in
lemma eval_mem (i : Fin m) (p : Plane k) (hp : p ∈ (Frame.point a f).1.val) :
    rawEval g i p = 0 := by
  change (fromHom a f).normal p = 0 at hp
  simp [eval_normal a f g hg,hp]

def evaluate (hg : ∀ x, g (includeBase S x) = f x) (i : Fin m) : E a f →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (rawEval g i) (eval_mem a f g hg i)

lemma evaluate_mk (hg : ∀ x, g (includeBase S x) = f x) (i : Fin m) (p : Plane k) :
    evaluate a f g hg i (Ideal.Quotient.mk _ p) = rawEval g i p := rfl

lemma trace_evaluate (hg : ∀ x, g (includeBase S x) = f x) (y : E a f) :
    LinearMap.trace k (E a f) (LinearMap.mul k (E a f) y) = ∑ i, evaluate a f g hg i y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  change LinearMap.trace k (E a f) (LinearMap.mul k (E a f) (Ideal.Quotient.mkₐ k _ p)) =
    ∑ i, evaluate a f g hg i (Ideal.Quotient.mkₐ k _ p)
  induction p using plane_induction with
  | h p q =>
    refine (trace_sum a f p q g hg).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (rawEval_mon g i p q).symm
  | a p q hp hq => simp only [map_add,hp,hq,Finset.sum_add_distrib]
  | s r p hp => simp only [map_smul,hp,Finset.smul_sum]

end IsoComm.V19.Hilb.Cycle
