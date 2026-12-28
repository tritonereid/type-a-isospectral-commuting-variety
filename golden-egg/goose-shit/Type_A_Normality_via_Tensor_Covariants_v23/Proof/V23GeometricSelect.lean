import Proof.V23GeometricProjection
import Proof.V23GeometricFactors
import Proof.V23GeometricLift
import Proof.V19DepthFamSelect

/-!
# Pullback of the individual universal ideals as sheaves of modules

The coordinate projection is flat on the chosen charts. Its sheaf
pullback therefore identifies with the ideal of the selected incidence
subscheme. This gives the module version of the ideal-sheaf identity
in Definition 3.4.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued TensorProduct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent
open External Smooth IsoComm.V19.Hilb.Frame IsoComm.V19.Hilb.Frame.Global
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma transport_base {L K : Finset (Fin (count 0 m))} (e : L = K)
    (hL : L.Nonempty) (hK : K.Nonempty) :
    contramap (transport e).toAlgHom ≫ baseMap L hL = baseMap K hK := by
  subst K
  change contramap (AlgHom.id ℂ (A L)) ≫ _ = _
  rw [contra_id,Category.id_comp]

lemma selection_coords (hS : S.Nonempty) (i : Fin n) :
    (selection hS i).comp (markRing (one S)) = (markRing S).comp (pick i) := by
  apply MvPolynomial.algHom_ext
  intro k
  rw [AlgHom.comp_apply,AlgHom.comp_apply,pick,MvPolynomial.rename_X,
    markRing,markRing,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
  rcases k with k|k
  · fin_cases k
    exact selection_x hS i
  · fin_cases k
    exact selection_y hS i

lemma selection_square (hS : S.Nonempty) (i : Fin n) :
    baseMap S hS ≫ selectPoint m i =
      contramap (selection hS i) ≫ baseMap (one S) (one_nonempty hS) := by
  apply (marked_product 1 m).hom_ext
  · rw [Category.assoc,select_forget,Category.assoc,baseMap_forget,baseMap_forget,
      forgetChart,forgetChart,← Category.assoc,← contra_comp,selection_base,
      contra_comp,Category.assoc,transport_base]
  · rw [Category.assoc,select_mark,Category.assoc,baseMap_mark,← Category.assoc,
      baseMap_mark,← contra_comp,← contra_comp,selection_coords]

lemma selection_step (hS : S.Nonempty) (h : S ⊆ T) (i : Fin n) :
    (restrictCoeffs h).comp (selection hS i) =
      (selection (hS.mono h) i).comp (restrictCoeffs (one_mono h)) := by
  apply contra_inj
  apply (cancel_mono (baseMap (one S) (one_nonempty hS))).mp
  rw [contra_comp,contra_comp,Category.assoc,Category.assoc,← selection_square]
  change Spec.map (CommRingCat.ofHom (inclBase h)) ≫ baseMap S hS ≫ selectPoint m i =
    _ ≫ Spec.map (CommRingCat.ofHom (inclBase (one_mono h))) ≫ baseMap (one S) _
  rw [← Category.assoc,baseMap_comp h hS (hS.mono h),
    baseMap_comp _ _ (one_nonempty (hS.mono h)),selection_square]

lemma selection_ideal (hS : S.Nonempty) (i : Fin n) :
    (baseUniversal (one S) 0).map (selection hS i).toRingHom = baseUniversal S i := by
  have e := selected_test m i (baseMap S hS)
  change (incidence m (0 : Fin 1)).atTest _ (baseMap S hS ≫ selectPoint m i) = _ at e
  rw [selection_square hS i,contramap,← TestIdeal.map,incidence_chart,incidence_chart] at e
  exact e

def factorEquiv (hS : S.Nonempty) (i : Fin n) :
    letI := (selection hS i).toRingHom.toAlgebra
    A S ⊗[A (one S)] baseUniversal (one S) 0 ≃ₗ[A S] baseUniversal S i := by
  letI := (selection hS i).toRingHom.toAlgebra
  have : Module.Flat (A (one S)) (A S) := selection_flat hS i
  exact (External.pull (A S) (baseUniversal (one S) 0)).trans
    (LinearEquiv.ofEq _ _ (selection_ideal hS i))

lemma factorEquiv_value (hS : S.Nonempty) (i : Fin n) (s : A S)
    (x : baseUniversal (one S) 0) :
    letI := (selection hS i).toRingHom.toAlgebra
    (factorEquiv hS i (s ⊗ₜ[A (one S)] x)).val = s * selection hS i x.val := by
  let := (selection hS i).toRingHom.toAlgebra
  have : Module.Flat (A (one S)) (A S) := selection_flat hS i
  exact External.pull_tmul _ _ s x

lemma factorEquiv_step (hS : S.Nonempty) (h : S ⊆ T) (i : Fin n)
    (s : A S) (x : baseUniversal (one S) 0) :
    letI := (selection hS i).toRingHom.toAlgebra
    letI := (selection (hS.mono h) i).toRingHom.toAlgebra
    factorEquiv (hS.mono h) i
      (inclBase h s ⊗ₜ[A (one T)] factorRes (one_mono h) 0 x) =
      factorRes h i (factorEquiv hS i (s ⊗ₜ[A (one S)] x)) := by
  let := (selection hS i).toRingHom.toAlgebra
  let := (selection (hS.mono h) i).toRingHom.toAlgebra
  apply Subtype.ext
  change _ = inclBase h (factorEquiv hS i _).val
  rw [factorEquiv_value,factorEquiv_value,map_mul]
  exact congrArg (inclBase h s * ·) (DFunLike.congr_fun (selection_step hS h i).symm x.val)

def selectLift (m : ℕ) (i : Fin n) :
    Cartesian.Lift (selectPoint m i) (incidenceDiagram m (0 : Fin 1)) (incidenceDiagram m i) where
  idx j := ⟨one j.val,one_nonempty j.property⟩
  mono := fun _ _ h => one_mono h
  alg j := (selection j.property i).toRingHom.toAlgebra
  square j := selection_square j.property i
  equiv j := factorEquiv j.property i
  step := fun {j _} h => factorEquiv_step j.property h i

abbrev universalIdeal (m : ℕ) : (Glued.base 1 m).Modules := factor m (0 : Fin 1)

def selectedIdeal (m : ℕ) (i : Fin n) :
    P (selectPoint m i) (universalIdeal m) ≅ factor m i :=
  (selectLift m i).iso

theorem selectedIdeal_chart (hS : S.Nonempty) (i : Fin n) :
    (((Iuniv m).comap (selectPoint m i)).comap (baseMap S hS)).ideal
      ⟨⊤,isAffineOpen_top _⟩ =
    (baseUniversal S i).map (Scheme.ΓSpecIso (.of (A S))).inv.hom := by
  rw [universal_pull,Izi_chart]

end IsoComm.V19.Hilb.Geometric
