import Proof.V19CxFrameBoxes

/-!
# The marked chart is the product of the unmarked chart and the plane factors
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


abbrev Spectators (S : Finset (Fin (count n m))) :=
  MvPolynomial (Fin n ⊕ Fin n) (A (bare S))

def insertBase (a : ↥S) : A (bare S) →ₐ[ℂ] A S :=
  (universal (erasePoints a) (canonical a) ((plus_erase a _).mpr (canonical_plus a))
    Fin.elim0 Fin.elim0).choose

lemma insertBase_col (a : ↥S) (p q : ℕ) (i : Fin m) :
    insertBase a (Smooth.col (erasePoints a) p q i) = Smooth.col a p q i :=
  (universal (erasePoints a) (canonical a) ((plus_erase a _).mpr (canonical_plus a))
    Fin.elim0 Fin.elim0).choose_spec.1.1 p q i

def vars (S : Finset (Fin (count n m))) (k : Fin n ⊕ Fin n) : Spectators S := MvPolynomial.X k

def spectatorData (a : ↥S) : Data m (Spectators S) :=
  (canonical (erasePoints a)).map MvPolynomial.C

lemma spectator_data (a : ↥S) : (spectatorData a).Plus a :=
  (plus_erase a _).mp ((canonical (erasePoints a)).map_plus _ _ (canonical_plus (erasePoints a)))

def expand (a : ↥S) : A S →ₐ[ℂ] Spectators S :=
  (universal a (spectatorData a) (spectator_data a)
    (fun i => vars S (.inl i)) (fun i => vars S (.inr i))).choose

lemma expand_col (a : ↥S) (p q : ℕ) (i : Fin m) :
    expand a (Smooth.col a p q i) = MvPolynomial.C (Smooth.col (erasePoints a) p q i) :=
  (universal a (spectatorData a) (spectator_data a)
    (fun i => vars S (.inl i)) (fun i => vars S (.inr i))).choose_spec.1.1 p q i

lemma expand_x (a : ↥S) (i : Fin n) : expand a (sx S i) = MvPolynomial.X (.inl i) :=
  (universal a (spectatorData a) (spectator_data a)
    (fun i => vars S (.inl i)) (fun i => vars S (.inr i))).choose_spec.1.2.1 i

lemma expand_y (a : ↥S) (i : Fin n) : expand a (sy S i) = MvPolynomial.X (.inr i) :=
  (universal a (spectatorData a) (spectator_data a)
    (fun i => vars S (.inl i)) (fun i => vars S (.inr i))).choose_spec.1.2.2 i

lemma expand_base (a : ↥S) (u : A (bare S)) :
    expand a (insertBase a u) = MvPolynomial.C u := by
  have h : (expand a).comp (insertBase a) = IsScalarTower.toAlgHom ℂ (A (bare S))
      (Spectators S) := by
    apply hom_ext (erasePoints a) _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    intro p q j
    rw [AlgHom.comp_apply,insertBase_col,expand_col]
    rfl
  exact DFunLike.congr_fun h u

def assemble (a : ↥S) : Spectators S →ₐ[ℂ] A S :=
  aevalTower (insertBase a) (Sum.elim (sx S) (sy S))

lemma assemble_expand (a : ↥S) : (assemble a).comp (expand a) = AlgHom.id ℂ (A S) := by
  apply hom_ext a
  · intro p q i
    rw [AlgHom.comp_apply,expand_col,assemble,aevalTower_C,insertBase_col]
    rfl
  · intro i
    rw [AlgHom.comp_apply,expand_x,assemble,aevalTower_X]
    rfl
  · intro i
    rw [AlgHom.comp_apply,expand_y,assemble,aevalTower_X]
    rfl

lemma expand_assemble (a : ↥S) : (expand a).comp (assemble a) = AlgHom.id ℂ (Spectators S) := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro x
    change expand a (assemble a (MvPolynomial.C x)) = MvPolynomial.C x
    rw [assemble,aevalTower_C,expand_base]
  · intro k
    change expand a (assemble a (MvPolynomial.X k)) = MvPolynomial.X k
    rw [assemble,aevalTower_X]
    cases k with
    | inl i => exact expand_x a i
    | inr i => exact expand_y a i

def spectatorEquiv (a : ↥S) : A S ≃ₐ[ℂ] Spectators S :=
  AlgEquiv.ofAlgHom (expand a) (assemble a) (expand_assemble a) (assemble_expand a)

end IsoComm.V19.Hilb.Frame

