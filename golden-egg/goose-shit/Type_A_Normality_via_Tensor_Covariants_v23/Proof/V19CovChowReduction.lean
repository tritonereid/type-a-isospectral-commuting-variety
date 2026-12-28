import Proof.V19CovChow

/-!
# The reduced fibre product on an affine chart of Definition 3.1

The trace of any element of the fibre-product ring comes from the
unordered chart. Its kernel under multiplication is therefore nil.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open Cx Coloring Smooth
open scoped Classical TensorProduct
variable {n m : ℕ} {S : Finset (Fin (count n m))}
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

lemma trace_poly (p : R n m) : (∑ g : Orderings m, qPoly g p) ∈ inv n m := by
  intro g
  rw [map_sum]
  simp only [← qPoly_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun i => qPoly i p)

lemma trace_origin (x : D S) :
    ∃ a : A S, ∑ g, actD S g x = a ⊗ₜ[B n m] (1 : R n m) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by simp only [map_add,Finset.sum_add_distrib,ha,hb,TensorProduct.add_tmul]⟩
  | tmul a p =>
    let b : B n m := ⟨_,trace_poly p⟩
    refine ⟨b • a,?_⟩
    simp only [actD_tmul,← TensorProduct.tmul_sum]
    rw [TensorProduct.smul_tmul]
    exact congrArg (fun p : R n m => a ⊗ₜ[B n m] p) (mul_one b.val).symm

lemma fixed_zero (x : D S) (hx : mult S x = 0) (hf : ∀ g, actD S g x = x) : x = 0 := by
  obtain ⟨a,ha⟩ := trace_origin x
  simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  have hz : a = 0 := by
    apply base_inj S
    have h := congrArg (mult S) ha
    rw [map_mul,hx,mul_zero] at h
    exact ((mult S).commutes a).symm.trans (h.symm.trans (map_zero (includeBase S)).symm)
  rw [hz,TensorProduct.zero_tmul] at ha
  have hu : IsUnit (Fintype.card (Orderings m) : D S) := by
    have hu : IsUnit (Fintype.card (Orderings m) : ℂ) :=
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit
    simpa only [map_natCast] using
      hu.map ((algebraMap (A S) (D S)).comp (algebraMap ℂ (A S)))
  exact (hu.mul_right_eq_zero).mp ha

theorem ker_nilradical (S : Finset (Fin (count n m))) :
    RingHom.ker (mult S).toRingHom = nilradical (D S) := by
  ext x
  rw [RingHom.mem_ker,mem_nilradical]
  refine ⟨nilpotent (mult S).toRingHom (actD S) actD_one actD_mul ?_ fixed_zero,?_⟩
  · intro y hy g
    change mult S y = 0 at hy
    change mult S _ = 0
    rw [mult_actD,hy,map_zero]
  · exact fun hx => IsNilpotent.eq_zero (hx.map (mult S).toRingHom)

def chartIso (hS : S.Nonempty) : D S ⧸ nilradical (D S) ≃+* U S :=
  (Ideal.quotEquivOfEq (ker_nilradical S).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=(mult S).toRingHom) (mult_surjective hS))

lemma chartIso_mk (hS : S.Nonempty) (x : D S) :
    chartIso hS (Ideal.Quotient.mk _ x) = mult S x := rfl

end IsoComm.V19.Hilb.Symmetric
