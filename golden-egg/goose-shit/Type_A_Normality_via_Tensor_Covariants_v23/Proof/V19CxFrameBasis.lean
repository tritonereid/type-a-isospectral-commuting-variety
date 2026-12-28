import Proof.V19CxFrameIdeal

/-!
# Free quotient bases and multiplication matrices
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


variable {I : Ideal (Plane T)} {b : Box m}

def project (I : Ideal (Plane T)) (b : Box m) : (Fin m → T) →ₗ[T] Plane T ⧸ I :=
  (Ideal.Quotient.mkₐ T I).toLinearMap.comp (combine b)

lemma project_eq (w : Fin m → T) :
    project I b w = Ideal.Quotient.mk I (combine b w) := rfl

lemma basis_iff : BasisAt I b ↔ Function.Bijective (project I b) := by
  constructor
  · intro h
    constructor
    · intro w v hw
      apply (h (combine b w)).unique
      · rw [sub_self]
        exact zero_mem _
      · exact Ideal.Quotient.eq.mp hw
    · intro y
      obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨w,hw,-⟩ := h f
      exact ⟨w,(Ideal.Quotient.eq.mpr hw).symm⟩
  · intro h f
    obtain ⟨w,hw⟩ := h.2 (Ideal.Quotient.mk I f)
    exact ⟨w,Ideal.Quotient.eq.mp hw.symm,
      fun z hz => h.1 ((Ideal.Quotient.eq.mpr hz).symm.trans hw.symm)⟩

namespace BasisAt
variable (h : BasisAt I b)

def basisEquiv : (Fin m → T) ≃ₗ[T] Plane T ⧸ I :=
  LinearEquiv.ofBijective (project I b) (basis_iff.mp h)

lemma basisEquiv_apply (w : Fin m → T) :
    h.basisEquiv w = Ideal.Quotient.mk I (combine b w) := rfl

def coordinates : Plane T →ₗ[T] Fin m → T :=
  h.basisEquiv.symm.toLinearMap.comp (Ideal.Quotient.mkₐ T I).toLinearMap

lemma coordinates_apply (f : Plane T) :
    h.coordinates f = h.basisEquiv.symm (Ideal.Quotient.mk I f) := rfl

lemma coordinates_combine (w : Fin m → T) : h.coordinates (combine b w) = w :=
  h.basisEquiv.symm_apply_apply _

lemma coordinates_zero (f : Plane T) : h.coordinates f = 0 ↔ f ∈ I := by
  rw [h.coordinates_apply,map_eq_zero_iff _ h.basisEquiv.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

lemma remainder (f : Plane T) : f - combine b (h.coordinates f) ∈ I := by
  rw [← h.coordinates_zero,map_sub,h.coordinates_combine,sub_self]

def action (p : Plane T) : Module.End T (Fin m → T) where
  toFun w := h.coordinates (p * combine b w)
  map_add' u v := by rw [map_add,mul_add,map_add]
  map_smul' r u := by rw [map_smul,mul_smul_comm,map_smul]; rfl

lemma act (p f : Plane T) :
    (h.action p).toMatrix' *ᵥ h.coordinates f = h.coordinates (p * f) := by
  rw [LinearMap.toMatrix'_mulVec]
  change h.coordinates (p * combine b (h.coordinates f)) = _
  symm
  rw [← sub_eq_zero,← map_sub,← mul_sub,h.coordinates_zero]
  exact Ideal.mul_mem_left _ _ (h.remainder f)

lemma mul_commute (x y : Plane T) :
    (h.action x).toMatrix' * (h.action y).toMatrix' =
      (h.action y).toMatrix' * (h.action x).toMatrix' := by
  ext i j : 1
  let v : Fin m → T := Pi.single j 1
  have e : ((h.action x).toMatrix' * (h.action y).toMatrix') *ᵥ v =
      ((h.action y).toMatrix' * (h.action x).toMatrix') *ᵥ v := by
    rw [← h.coordinates_combine v,← mulVec_mulVec,← mulVec_mulVec,h.act,h.act,h.act,h.act,
      mul_left_comm x]
  unfold v at e
  rw [mulVec_single_one,mulVec_single_one] at e
  exact congrFun e i

end BasisAt

end IsoComm.V19.Hilb.Frame

