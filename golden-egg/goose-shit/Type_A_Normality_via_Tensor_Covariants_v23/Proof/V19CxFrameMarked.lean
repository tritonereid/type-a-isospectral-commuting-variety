import Proof.V19CxFrameBaseChange
import Proof.V19CxUniversal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The universal ideal pulled back along each spectator point
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


def family (a : ↥S) : Ideal (Plane (A S)) := (canonical a).ideal

lemma canonical_normalized (a : ↥S) : (canonical a).Normalized (box a) := col_box a

lemma canonical_plus (a : ↥S) : (canonical a).Plus a := by
  refine ⟨canonical_normalized a,fun j => ?_⟩
  change IsUnit (Matrix.of fun i k => Smooth.col a (box j k).1.val (box j k).2.val i).det
  rw [← rat_det]
  exact isUnit_iff_exists_inv.mpr ⟨rat j (box a),by rw [rat_mul,rat_self]⟩

def familyChart (a : ↥S) : Chart S (A S) :=
  (canonical a).chart a (canonical_plus a)

theorem family_basis (a i : ↥S) : BasisAt (family a) (box i) :=
  (familyChart a).property i

def marked (S : Finset (Fin (count n m))) (i : Fin n) : Plane (A S) →+* A S :=
  MvPolynomial.eval ![sx S i,sy S i]

def markedOrdered (S : Finset (Fin (count n m))) (i : Fin n) : Plane (A S) →+* U S :=
  (includeBase S).comp (marked S i)

lemma marked_mon (S : Finset (Fin (count n m))) (i : Fin n) (p q : ℕ) :
    markedOrdered S i (mon p q) = zpow S i p q := by
  simp only [markedOrdered,marked,RingHom.comp_apply,mon,map_mul,map_pow,eval_X]
  rfl

lemma marked_combine (a : ↥S) (i : Fin n) (v : Fin m → A S) :
    markedOrdered S i (combine (box a) v) = synth a i (includeBase S ∘ v) := by
  change markedOrdered S i (∑ j, v j • mon (box a j).1.val (box a j).2.val) = _
  rw [map_sum,synth]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.smul_eq_C_mul,map_mul,marked_mon,mul_comm]
  change _ * includeBase S (MvPolynomial.eval _ (MvPolynomial.C (v j))) = _
  rw [eval_C]
  rfl

lemma marked_rel (a : ↥S) (i : Fin n) (p q : ℕ) :
    markedOrdered S i ((canonical a).rel (box a) p q) = residual a i p q := by
  rw [Data.rel,map_sub,marked_mon,marked_combine]
  rfl

theorem family_ordered (a : ↥S) (i : Fin n) :
    (family a).map (markedOrdered S i) = Hilb.universal S i := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap,family,(canonical a).ideal_le (canonical_normalized a)]
    intro p q
    rw [Ideal.mem_comap,marked_rel]
    exact residual_mem a i p q
  · rw [← remainders_eq a i]
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨p,q⟩,rfl⟩
    change residual a i p q ∈ (family a).map (markedOrdered S i)
    rw [← marked_rel]
    exact Ideal.mem_map_of_mem _ ((canonical a).rel_mem (canonical_normalized a) _ _)

theorem family_marked (a : ↥S) (i : Fin n) :
    (family a).map (marked S i) = External.baseUniversal S i := by
  have hS : S.Nonempty := ⟨_,a.property⟩
  have := External.faithful hS
  apply Ideal.map_injective_of_faithfullyFlat (B:=U S)
  rw [Ideal.map_map,External.pull_universal hS]
  exact family_ordered a i

end IsoComm.V19.Hilb.Frame

