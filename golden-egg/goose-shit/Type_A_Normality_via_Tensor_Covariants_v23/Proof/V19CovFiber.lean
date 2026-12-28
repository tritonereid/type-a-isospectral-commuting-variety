import Proof.V19CovFiberVelocity
import Proof.V19DepthStratum
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# The dimension bound for the ordered Hilbert fibers

This is the upper bound in (4) on each nonempty chart intersection.
The proof works over the residue field at every prime and does not
require an algebraically closed residue field. One x-coordinate from
each distinct point suffices for the final dimension estimate.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open scoped TensorProduct Classical
variable {n m : ℕ}

namespace Fiber
variable (k : Type*) [Field k] [Algebra ℂ k] [Algebra (R n m) k]
variable [IsScalarTower ℂ (R n m) k] (S : Finset (Fin (count n m)))

def balance : Ext k S →ₐ[k] k ⊗[R n m] ↥(ordered n m S) :=
  Algebra.TensorProduct.mapOfCompatibleSMul (R n m) ℂ k k _

lemma balance_eqn (p : R n m) : balance k S (eqn k S p) = 0 := by
  rw [eqn,map_sub,AlgHom.commutes,sub_eq_zero,poly_apply,balance,
    Algebra.TensorProduct.mapOfCompatibleSMul_tmul]
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul p).symm

lemma balanced_dim (T : Finset (Fin m)) :
    ringKrullDim (k ⊗[R n m] ↥(ordered n m S)) ≤ ringKrullDim (Ext k S ⧸ cuts k S T) := by
  let f := (balance k S).toRingHom
  have hu (p : R n m) : eqn k S p ∈ RingHom.ker f := balance_eqn k S p
  have hi : initial k S ≤ RingHom.ker f := cut_le bot_le fun _ _ => hu _
  have h : cuts k S T ≤ RingHom.ker f := cut_le hi fun _ _ => hu _
  apply ringKrullDim_le_of_surjective (Ideal.Quotient.lift (cuts k S T) f (fun _ ha => h ha))
  intro y
  obtain ⟨x,hx⟩ := Algebra.TensorProduct.mapOfCompatibleSMul_surjective
    (R n m) ℂ k k (ordered n m S) y
  exact ⟨Ideal.Quotient.mk _ x,hx⟩

lemma choose_points {α : Type*} [DecidableEq α] (s : Stratum n m α) :
    ∃ T : Finset (Fin m), T.card = s.ps.card ∧ Set.InjOn s.p (T : Set (Fin m)) := by
  choose i hi using fun z : s.ps => (s.mem_ps z.1).mp z.2
  have hinj : Function.Injective i := by
    intro z w he
    apply Subtype.ext
    rw [← hi z,← hi w,he]
  refine ⟨Finset.univ.image i,?_,?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe]
  · intro a ha b hb hab
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
    rw [hi,hi] at hab
    exact congrArg i (Subtype.ext hab)

end Fiber

theorem fiber_dim_all (P : Ideal (R n m)) [P.IsPrime] (S : Finset (Fin (count n m))) :
    ringKrullDim (P.Fiber (ordered n m S)) ≤ (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  let s := PrimeStratum P
  obtain ⟨T,hc,ht⟩ := Fiber.choose_points s
  have hs : ∀ i ∈ T, ∀ j ∈ T, j ≠ i →
      algebraMap (R n m) P.ResidueField (px n i) ≠ algebraMap (R n m) P.ResidueField (px n j) ∨
      algebraMap (R n m) P.ResidueField (py n i) ≠ algebraMap (R n m) P.ResidueField (py n j) := by
    intro i hi j hj hji
    by_contra! h
    apply hji
    symm
    apply ht hi hj
    exact Prod.ext (P.injective_algebraMap_quotient_residueField h.1)
      (P.injective_algebraMap_quotient_residueField h.2)
  have : CharZero P.ResidueField := charZero_of_injective_algebraMap
    (algebraMap ℂ P.ResidueField).injective
  apply Fiber.dim_cancel T.card
  refine (add_le_add_left (Fiber.balanced_dim P.ResidueField S T) _).trans
    ((Fiber.cuts_dim P.ResidueField S T hs).trans ?_)
  change (m : WithBot ℕ∞) ≤ (s.pfiber : WithBot ℕ∞) + T.card
  rw [hc,← Nat.cast_add,Stratum.pfiber,Nat.sub_add_cancel s.ps_card]

theorem fiber_dim (P : Ideal (R n m)) [P.IsPrime] (S : Finset (Fin (count n m)))
    (_hS : S.Nonempty) :
    ringKrullDim (P.Fiber (ordered n m S)) ≤ (↑(PrimeStratum P).pfiber : WithBot ℕ∞) :=
  fiber_dim_all P S

end IsoComm.V19.Hilb
