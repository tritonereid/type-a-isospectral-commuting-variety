import Proof.V19CxFrameSpectator
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Plane projections as polynomial extensions of the unmarked chart
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


def pair (i : Fin n) : Fin 2 → Fin n ⊕ Fin n := ![.inl i,.inr i]

lemma pair_inj (i : Fin n) : Function.Injective (pair i) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [pair] at h ⊢

abbrev Others (i : Fin n) := ↥(Set.range (pair i))ᶜ

def splitPair (i : Fin n) : Others i ⊕ Fin 2 ≃ Fin n ⊕ Fin n :=
  ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective _ (pair_inj i))
    (Equiv.refl _))).trans (Equiv.Set.sumCompl _)

lemma split_inr (i : Fin n) (k : Fin 2) : (splitPair i).symm (pair i k) = .inr k :=
  (splitPair i).symm_apply_apply (.inr k)

abbrev Unmarked (S : Finset (Fin (count n m))) := Plane (A (bare S))

def projectPlane (a : ↥S) (i : Fin n) : Unmarked S →ₐ[ℂ] A S :=
  aevalTower (insertBase a) ![sx S i,sy S i]

lemma project_C (a : ↥S) (i : Fin n) (u : A (bare S)) :
    projectPlane a i (MvPolynomial.C u) = insertBase a u := aevalTower_C _ _ _

lemma project_X (a : ↥S) (i : Fin n) (k : Fin 2) :
    expand a (projectPlane a i (MvPolynomial.X k)) = MvPolynomial.X (pair i k) := by
  rw [projectPlane,aevalTower_X]
  fin_cases k
  · exact expand_x a i
  · exact expand_y a i

def separate (a : ↥S) (i : Fin n) :
    A S ≃+* MvPolynomial (Others i) (Unmarked S) :=
  (spectatorEquiv a).toRingEquiv.trans
    ((renameEquiv (A (bare S)) (splitPair i).symm).trans
      (sumAlgEquiv (A (bare S)) (Others i) (Fin 2))).toRingEquiv

theorem separate_project (a : ↥S) (i : Fin n) :
    (separate a i).toRingHom.comp (projectPlane a i).toRingHom = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro u
    change sumAlgEquiv _ _ _ (rename (splitPair i).symm
      (expand a (projectPlane a i (MvPolynomial.C u)))) = _
    rw [project_C,expand_base,rename_C,sumAlgEquiv_C_inl]
  · intro k
    change sumAlgEquiv _ _ _ (rename (splitPair i).symm
      (expand a (projectPlane a i (MvPolynomial.X k)))) = _
    rw [project_X,rename_X,split_inr,sumAlgEquiv_X_inr]

abbrev prAlg (a : ↥S) (i : Fin n) : Algebra (Unmarked S) (A S) :=
  (projectPlane a i).toRingHom.toAlgebra

def separateLinear (a : ↥S) (i : Fin n) :
    let := prAlg a i
    A S ≃ₗ[Unmarked S] MvPolynomial (Others i) (Unmarked S) := by
  let := prAlg a i
  exact
    { toEquiv := (separate a i).toEquiv
      map_add' := map_add (separate a i)
      map_smul' r x := by
        change separate a i (r • x) = r • separate a i x
        rw [Algebra.smul_def,map_mul,Algebra.smul_def]
        exact congrArg (· * separate a i x) (DFunLike.congr_fun (separate_project a i) r) }

theorem projection_flat (a : ↥S) (i : Fin n) :
    let := prAlg a i
    Module.Flat (Unmarked S) (A S) := by
  let := prAlg a i
  exact Module.Flat.of_linearEquiv (separateLinear a i)

end IsoComm.V19.Hilb.Frame

