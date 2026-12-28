import Proof.V24BaseOpenCoefficients

/-!
# Concentration in degree zero over the first layer

Vanishing of each positive cohomology sheaf is local on the ambient
scheme. The no-incidence calculation and the differential on the
single-diagonal opens suffice for this argument.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open TopologicalSpace

section
variable {X : Scheme.{0}} (U : X.Opens) (M : X.Modules)

/-- Apply the restriction-stalk isomorphisms at a point in the two opens. -/
lemma by_neighbourhoods (h : ∀ x ∈ U, ∃ W : X.Opens,
    x ∈ W ∧ IsZero ((restrictFunctor W.ι).obj M)) :
    IsZero ((restrictFunctor U.ι).obj M) := by
  apply (Ringed.underlying_zero_iff (R:=U.toScheme.ringCatSheaf) _).mpr
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  obtain ⟨W,hx,hw⟩ := h x.val x.property
  let y : W.toScheme := ⟨x.val,hx⟩
  have hz := (SingleMark.stalk y).map_isZero hw
  exact hz.of_iso (((restrictStalkNatIso U.ι x).app M) ≪≫
    ((restrictStalkNatIso W.ι y).app M).symm)

end

abbrev charts (n m : ℕ) : (Parts.space n m).Opens :=
  clear n m ⊔ ⨆ k, ⨆ i, isolated k i

lemma first_covered (n m : ℕ) : Parts.U n m 1 ≤ charts n m := by
  rw [cover n m]
  exact sup_le_sup inf_le_right
    (iSup_mono fun k => iSup_mono fun i => inf_le_left.trans inf_le_left)

theorem upper (U : (Parts.space n m).Opens) (hu : U ≤ charts n m) :
    (cov U).IsLE 0 := by
  refine (isLE_iff _ _).mpr ?_
  intro a ha
  refine IsZero.of_iso ?_
    ((Ringed.exactCohomology (restrictFunctor U.ι) a).app (Comparison.covPlus n m))
  apply by_neighbourhoods
  intro x hx
  have pick (W : (Parts.space n m).Opens) (h : (cov W).IsLE 0) :
      IsZero ((restrictFunctor W.ι).obj
        ((homologyFunctor _ a).obj (Sheaves.covariants n m))) :=
    (isZero_of_isLE (cov W) 0 a ha).of_iso
      ((Ringed.exactCohomology (restrictFunctor W.ι) a).app (Comparison.covPlus n m)).symm
  rcases Opens.mem_sup.mp (hu hx) with h|h
  · exact ⟨clear n m,h,pick _ (nonpositive_clear _ le_rfl)⟩
  · obtain ⟨k,hk⟩ := Opens.mem_iSup.mp h
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hk
    exact ⟨isolated k i,hi,pick _ (nonpositive_isolated _ k i le_rfl)⟩

theorem first_upper (n m : ℕ) : (cov (Parts.U n m 1)).IsLE 0 :=
  upper _ (first_covered n m)


end IsoComm.V23.BaseOpen
