import Proof.V19CxFrameMarked
import Proof.V19CxTensorRes

/-!
# Universal families on chart intersections and the ordered graph test
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


def test (S : Finset (Fin (count n m))) (k : Fin m) : Plane (A S) →+* U S :=
  MvPolynomial.eval₂Hom (includeBase S) ![xp S k,yp S k]

lemma test_mon (S : Finset (Fin (count n m))) (k : Fin m) (p q : ℕ) :
    test S k (mon p q) = values S p q k := by
  simp only [test,mon,map_mul,map_pow,eval₂Hom_X']
  rfl

lemma test_eq (a : ↥S) (k : Fin m) (f : Plane (A S)) :
    test S k f = ∑ j, mat a k j * includeBase S ((canonical a).normal f j) := by
  induction f using plane_induction with
  | h p q =>
    rw [test_mon,Data.normal_mon]
    exact (sum_coeff a p q k).symm
  | a x y hx hy =>
    simp only [map_add,hx,hy,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  | s r x hx =>
    rw [map_smul (canonical a).normal,MvPolynomial.smul_eq_C_mul,map_mul (test S k),hx]
    have he : test S k (MvPolynomial.C r) = includeBase S r := eval₂Hom_C _ _ _
    rw [he,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm]

theorem family_test (a : ↥S) (f : Plane (A S)) :
    f ∈ family a ↔ ∀ k : Fin m, test S k f = 0 := by
  rw [family,Data.mem_ideal]
  constructor
  · intro h k
    rw [test_eq a k f,h]
    simp
  · intro h
    have e : includeBase S ∘ (canonical a).normal f = 0 := by
      apply Interpolation.injective a
      rw [mulVec_zero]
      exact funext fun k => (test_eq a k f).symm.trans (h k)
    funext j
    apply base_inj S
    rw [Pi.zero_apply,map_zero]
    exact congrFun e j

theorem family_eq (a b : ↥S) : family a = family b := by
  ext f
  rw [family_test,family_test]

variable {W : Finset (Fin (count n m))}

def raiseIndex (a : ↥S) (h : S ⊆ W) : ↥W := ⟨a.val,h a.property⟩

lemma incl_col (a : ↥S) (h : S ⊆ W) (p q : ℕ) (j : Fin m) :
    inclBase h (Smooth.col a p q j) = Smooth.col (raiseIndex a h) p q j := by
  apply base_inj W
  suffices H : (External.incU h ∘ Interpolation.coeff a p q) =
      Interpolation.coeff (raiseIndex a h) p q from congrFun H j
  apply Interpolation.injective (raiseIndex a h)
  rw [eval_coeff]
  funext k
  have he := congrArg (External.incU h) (sum_coeff a p q k)
  simp only [map_sum,map_mul] at he
  exact he

theorem family_restrict (a : ↥S) (b : ↥W) (h : S ⊆ W) :
    (family a).map (MvPolynomial.map (inclBase h)) = family b := by
  rw [family_eq b (raiseIndex a h),family,family,
    (canonical a).map_ideal (inclBase h) (canonical_normalized a)]
  apply Data.ideal_eq_of_col
  exact fun p q => funext fun j => incl_col a h p q j

end IsoComm.V19.Hilb.Frame

