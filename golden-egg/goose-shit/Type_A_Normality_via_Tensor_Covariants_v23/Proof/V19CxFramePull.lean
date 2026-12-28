import Proof.V19CxFrameProjection
import Proof.V19CxTensor

/-!
# Actual tensor pullback of the unmarked universal ideal
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open TensorProduct

theorem family_expand (a : ↥S) :
    (family (erasePoints a)).map (MvPolynomial.map (insertBase a).toRingHom) = family a := by
  rw [family,family,(canonical (erasePoints a)).map_ideal _ (canonical_normalized _)]
  apply Data.ideal_eq_of_col
  exact fun p q => funext fun j => insertBase_col a p q j

theorem marked_project (a : ↥S) (i : Fin n) :
    (marked S i).comp (MvPolynomial.map (insertBase a).toRingHom) =
      (projectPlane a i).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro u
    rw [RingHom.comp_apply,map_C,marked,eval_C]
    exact (project_C a i u).symm
  · intro k
    rw [RingHom.comp_apply,map_X,marked,eval_X]
    exact (aevalTower_X _ _ k).symm

theorem project_family (a : ↥S) (i : Fin n) :
    (family (erasePoints a)).map (projectPlane a i).toRingHom = External.baseUniversal S i := by
  rw [← family_marked a i,← family_expand a,Ideal.map_map,marked_project]

abbrev PulledIdeal (a : ↥S) (i : Fin n) :=
  let := prAlg a i
  A S ⊗[Unmarked S] ↥(family (erasePoints a))

def pullIdeal (a : ↥S) (i : Fin n) :
    PulledIdeal a i ≃ₗ[A S] External.baseUniversal S i := by
  let := prAlg a i
  have : Module.Flat (Unmarked S) (A S) := projection_flat a i
  exact (External.pull (A S) (family (erasePoints a))).trans
    (LinearEquiv.ofEq _ _ (project_family a i))

lemma pullIdeal_tmul (a : ↥S) (i : Fin n) (u : A S) (x : family (erasePoints a)) :
    let := prAlg a i
    (pullIdeal a i (u ⊗ₜ[Unmarked S] x)).val = u * projectPlane a i x.val := by
  let := prAlg a i
  have : Module.Flat (Unmarked S) (A S) := projection_flat a i
  exact External.pull_tmul _ _ u x

end IsoComm.V19.Hilb.Frame

