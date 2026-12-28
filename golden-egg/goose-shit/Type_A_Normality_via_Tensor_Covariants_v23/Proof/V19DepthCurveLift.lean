import Proof.V19DepthCurvePair

/-! # Specialization of the actual common open in either chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ}

lemma lifts_patch {D E : R n m} {X Y W : Subalgebra (R n m) (K n m)}
    (hX : X = patch D) (hY : Y = patch E) (hW : W = X ⊔ Y)
    (h : X ≤ W) (hD : D ∈ altIdeal n m) (hD' : D ≠ 0) (hE' : E ≠ 0)
    (e : X ≃ₐ[ℂ] R n m)
    (he : (e.symm (jac n m)).val = embed n m E / embed n m D) :
    Lifts ((Subalgebra.inclusion h).toRingHom.comp e.symm.toRingHom) := by
  subst W
  let u := e.symm (jac n m)
  let : Algebra X ↥(X ⊔ Y) := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let : IsLocalization.Away u ↥(X ⊔ Y) := patch_away hX hY hD hD' hE' _ he
  intro φ hφ
  let g := φ.comp e.toRingHom
  have hg : IsUnit (g u) := by
    change IsUnit (φ (e (e.symm (jac n m))))
    rw [AlgEquiv.apply_symm_apply]
    exact hφ.isUnit
  refine ⟨IsLocalization.Away.lift u hg,?_⟩
  apply RingHom.ext
  intro p
  change IsLocalization.Away.lift u hg (algebraMap X ↥(X ⊔ Y) (e.symm p)) = φ p
  rw [IsLocalization.Away.lift_eq]
  exact congrArg φ (e.apply_symm_apply p)

lemma patch_y' (n m : ℕ) : ordered n m (ys n m) = patch (delta n (yPowers m)) := by
  rw [ys,patch_eq,index_y]

theorem lifts_x (n m : ℕ) : Lifts (fromX n m) := by
  apply lifts_patch (patch_X n m) (patch_y' n m) (ordered_union (xs n m) (ys n m))
    (ordered_mono Finset.subset_union_left) (delta_mem _ _) (powers_ne n m)
    (yPowers_ne n m) (isoX n m)
  rw [isoX_symm,transition_y,ratio,index_x]

theorem lifts_y (n m : ℕ) : Lifts (fromY n m) := by
  have hW : ordered n m (xy n m) = ordered n m (ys n m) ⊔ ordered n m (xs n m) := by
    rw [xy,ordered_union,sup_comm]
  exact lifts_patch (patch_y' n m) (patch_X n m) hW (ordered_mono Finset.subset_union_right)
    (delta_mem _ _) (yPowers_ne n m) (powers_ne n m) (isoY n m) (transition_yx n m)

end IsoComm.V19.Hilb.Curve
