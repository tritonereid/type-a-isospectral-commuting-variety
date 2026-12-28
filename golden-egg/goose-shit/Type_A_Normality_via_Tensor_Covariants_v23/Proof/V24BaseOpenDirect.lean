import Proof.V24BaseOpenFive

/-!
# Independent cohomological bounds for the first open

The positive direct images in (5) are supported at mixed incidences
and in ranks strictly above the degree. This follows from the Čech
calculation with dual Procesi operators. It suffices to construct
the base of the equivariant induction without a comparison of the
two derived objects on the entire ambient scheme.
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
open V19.Hyper V19.Hilb.External Sheaves
open V19.Hilb.Glued V19.Cech.Balance
open TopologicalSpace

abbrev region (n m : ℕ) : (Parts.space n m).Opens := Parts.U n m 1 ⊔ clear n m

lemma region_charts : region n m ≤ charts n m :=
  sup_le (first_covered n m) (clear_chart n m)

theorem stalk_away (p : Point n m) (hp : p ∈ region n m) (a : ℕ) (ha : 0 < a) :
    Subsingleton ↥((Upper.atPoint p a).obj (push5 n m)) := by
  have ht : Subsingleton (StalkH (T n m) p a) := by
    apply Module.notMem_support_iff.mp
    intro hm
    rcases Opens.mem_sup.mp hp with h|h
    · have hr : (pattern p).rank ≤ 1 := h
      have hw : a+1 ≤ (pattern p).rank := V19.Edge.twist_support a ha p hm
      omega
    · obtain ⟨k,i,he⟩ := (V19.Edge.twist_geometry a ha p hm).1
      exact (mem_clear p).mp h k i he
  have hv : Subsingleton (StalkH (model5 n m).complex p a) :=
    ((model5 n m).stalkIso p a).toEquiv.subsingleton_congr.mpr ht
  refine ((Upper.atPoint p a).mapIso (identify5 n m)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp ?_
  exact (IsoComm.V23.Affine.onStalk (R:=Sheaves.ring n m) p a
    (model5 n m).complex).toEquiv.subsingleton_congr.mpr hv

variable (U : (Parts.space n m).Opens)

theorem direct_upper (h : U ≤ region n m) : (geometric U).IsLE 0 := by
  refine (isLE_iff _ _).mpr ?_
  intro a ha
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine IsZero.of_iso ?_ ((Ringed.exactCohomology (restrictFunctor U.ι) d).app
    (Comparison.transformPlus n m))
  apply (Ringed.underlying_zero_iff (R:=U.toScheme.ringCatSheaf) _).mpr
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  have hz := AddCommGrpCat.isZero_iff_subsingleton.mpr
    (stalk_away x.val (h x.property) d (by omega))
  exact hz.of_iso ((restrictStalkNatIso U.ι x).app _)

theorem direct_nonnegative : (geometric U).IsGE 0 := by
  have hg : (push5 n m).IsGE 0 :=
    TStructure.t.isGE_of_iso (injectiveComparison (pushforward (pr₂ n m))
      (injectiveResolution (Geometric.five n m))) 0
  refine (isGE_iff _ _).mpr ?_
  intro a ha
  exact ((restrictFunctor U.ι).map_isZero (isZero_of_isGE (push5 n m) 0 a ha)).of_iso
    ((Ringed.exactCohomology (restrictFunctor U.ι) a).app (Comparison.transformPlus n m))


end IsoComm.V23.BaseOpen
