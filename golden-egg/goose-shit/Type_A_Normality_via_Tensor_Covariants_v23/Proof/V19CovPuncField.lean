import Proof.V19CovPuncWeights
import Proof.V19CovCycle

/-!
# Hilbert–Chow on geometric points by the trace criterion

Equality of the images on the symmetric quotient means precisely that
the spectator coordinates agree and the traces are those of the family
of ordered points.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {L : Type} [Field L] [Algebra ℂ L]
    (a : ↥S) (f : A S →ₐ[ℂ] L) (u : R n m →ₐ[ℂ] L)

def tuple (u : R n m →ₐ[ℂ] L) (j : Fin m) : Fin 2 → L := ![u (px n j),u (py n j)]

lemma tuple_perm (σ : Orderings m) (i : Fin m) :
    tuple (u.comp (qPoly σ)) i = tuple u (σ i) := by
  rw [tuple,tuple,AlgHom.comp_apply,AlgHom.comp_apply,q_px,q_py]

def spectators {T : Type} [CommRing T] [Algebra ℂ T] (f : A S →ₐ[ℂ] T)
    (u : R n m →ₐ[ℂ] T) : Prop :=
  ∀ i, f (sx S i) = u (zx m i) ∧ f (sy S i) = u (zy m i)

lemma ext_coords (g : R n m →ₐ[ℂ] L) (hf : spectators f u) (hg : spectators f g)
    (he : ∀ i, tuple g i = tuple u i) : g = u := by
  apply MvPolynomial.algHom_ext
  rintro ((i|i)|(j|j))
  · exact (hg i).1.symm.trans (hf i).1
  · exact (hg i).2.symm.trans (hf i).2
  · exact congrFun (he j) 0
  · exact congrFun (he j) 1

def tupleTest (z : Fin m → Fin 2 → L) (J : Ideal (Plane L)) : Prop :=
  ∀ p : Plane L, Algebra.trace L (Plane L ⧸ J) (Ideal.Quotient.mk _ p) =
    ∑ i, MvPolynomial.eval (z i) p

lemma test_lift (g : U S →ₐ[ℂ] L) (hg : ∀ x, g (includeBase S x) = f x) :
    tupleTest (tuple (Cycle.coords g)) (Frame.point a f).1.val :=
  fun p => Cycle.trace_evaluate a f g hg (Ideal.Quotient.mk _ p)

lemma field_iff [IsAlgClosed L] [CharZero L] :
    Cycle.representative f u ↔
      spectators f u ∧ tupleTest (tuple u) (Frame.point a f).1.val := by
  obtain ⟨g,hg⟩ := Cycle.lift_point ⟨_,a.property⟩ f
  have hz (σ : Orderings m) : spectators f ((Cycle.coords g).comp (qPoly σ)) := by
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,q_zx,q_zy]
    exact ⟨(hg (sx S i)).symm,(hg (sy S i)).symm⟩
  constructor
  · intro h
    obtain ⟨σ,rfl⟩ := Cycle.reordered f u h g hg
    refine ⟨hz σ,fun p => (test_lift a f g hg p).trans ?_⟩
    simp only [tuple_perm]
    exact (Equiv.sum_comp σ (fun i => MvPolynomial.eval (tuple (Cycle.coords g) i) p)).symm
  · rintro ⟨hu,ht⟩
    obtain ⟨σ,hσ⟩ := equal_eval (tuple u) (tuple (Cycle.coords g))
      (fun p => (ht p).symm.trans (test_lift a f g hg p))
    have he := ext_coords f u _ hu (hz σ) (fun i => by rw [tuple_perm,hσ])
    intro r
    exact (hg (Symmetric.chow S r)).symm.trans
      ((Symmetric.quotient_iff (Cycle.coords g) u).mpr ⟨σ,he⟩ r)

end IsoComm.V19.Hilb.Punctual
