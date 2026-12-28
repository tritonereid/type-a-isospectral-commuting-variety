import Proof.V19CxFramePull
import Proof.V19CxTensorRes

/-!
# The unmarked family and its pullbacks commute with chart restrictions
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


open External
variable {W : Finset (Fin (count n m))}

lemma bare_mono (h : S ⊆ W) : bare S ⊆ bare W :=
  by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨j,h hj,rfl⟩

lemma insertBase_eq (a b : ↥S) : insertBase a = insertBase b := by
  apply (point_bijective (erasePoints a)).1
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (funext fun j => Fin.elim0 j) (funext fun j => Fin.elim0 j))
  rw [point_ideal,point_ideal,family_expand a,family_eq (erasePoints a) (erasePoints b),
    family_expand b,family_eq a b]

lemma insertBase_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) :
    (restrictCoeffs h).comp (insertBase a) =
      (insertBase b).comp (restrictCoeffs (bare_mono h)) := by
  rw [insertBase_eq b (raiseIndex a h)]
  apply hom_ext (erasePoints a) _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  intro p q j
  rw [AlgHom.comp_apply,AlgHom.comp_apply,insertBase_col]
  change inclBase h (Smooth.col a p q j) =
    insertBase (raiseIndex a h)
      (inclBase (bare_mono h) (Smooth.col (erasePoints a) p q j))
  rw [incl_col,incl_col]
  exact (insertBase_col _ _ _ _).symm

theorem project_natural (a : ↥S) (b : ↥W) (h : S ⊆ W) (i : Fin n) :
    (inclBase h).comp (projectPlane a i).toRingHom =
      (projectPlane b i).toRingHom.comp (MvPolynomial.map (inclBase (bare_mono h))) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_C,project_C]
    exact DFunLike.congr_fun (insertBase_natural a b h) x
  · intro k
    rw [RingHom.comp_apply,RingHom.comp_apply,map_X]
    change inclBase h (projectPlane a i _) = projectPlane b i _
    rw [projectPlane,projectPlane,aevalTower_X,aevalTower_X]
    fin_cases k <;> rfl

def familyRes (a : ↥S) (b : ↥W) (h : S ⊆ W) :
    family (erasePoints a) →ₛₗ[MvPolynomial.map (σ := Fin 2) (inclBase (bare_mono h))] family (erasePoints b) :=
  External.restrict _ _ _ (fun _ hx => by
    rw [← family_restrict (erasePoints a) (erasePoints b) (bare_mono h)]
    exact Ideal.mem_map_of_mem _ hx)

def restrictPulled (a : ↥S) (b : ↥W) (h : S ⊆ W) (i : Fin n) :
    PulledIdeal a i →ₛₗ[inclBase h] PulledIdeal b i :=
  (pullIdeal b i).symm.toLinearMap.comp
    ((External.restrict (inclBase h) (baseUniversal S i) (baseUniversal W i)
      (preserves_base h i)).comp (pullIdeal a i).toLinearMap)

lemma restrictPulled_apply (a : ↥S) (b : ↥W) (h : S ⊆ W) (i : Fin n) (x : PulledIdeal a i) :
    (pullIdeal b i (restrictPulled a b h i x)).val = inclBase h (pullIdeal a i x).val := by
  rw [restrictPulled,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  rfl

end IsoComm.V19.Hilb.Frame

