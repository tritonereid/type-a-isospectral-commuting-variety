import Proof.V24BaseOpenTwoTerm

/-!
# The restricted complex in degrees zero and one

The cochain complex here is the termwise associated sheaf of the
actual complex of covariants, restricted to an arbitrary open in
the ambient affine space. The two-term description intertwines its
differential with the ordering-indexed quotient map on sheaves.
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
open scoped ZeroObject

variable (k : Fin m) (i : Fin n)

def rows : ShortComplex (ModuleCat.{0} (R n m)) :=
  ShortComplex.mk (ModuleCat.ofHom (inclusion k i)) (ModuleCat.ofHom (quotient k i))
    (ModuleCat.hom_ext (LinearMap.ext fun F => (row_exact k i _).mpr ⟨F,rfl⟩))

theorem rows_exact : (rows k i).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (row_exact k i))
    ((ModuleCat.mono_iff_injective _).mpr (inclusion_inj k i))
    ((ModuleCat.epi_iff_surjective _).mpr (quotient_surj k i))

variable (U : (Parts.space n m).Opens)


section
variable {B : CommRingCat.{0}} (V : (Spec B).Opens)
lemma onAdd : (on V).Additive := by unfold on; infer_instance
lemma onLeft : PreservesFiniteLimits (on V) := by unfold on; infer_instance
lemma onRight : PreservesFiniteColimits (on V) := by unfold on; infer_instance
end

instance restricted_add : (restrictTo U).Additive := onAdd (B:=Sheaves.ring n m) U
instance restricted_left : PreservesFiniteLimits (restrictTo U) := onLeft (B:=Sheaves.ring n m) U
instance restricted_right : PreservesFiniteColimits (restrictTo U) := onRight (B:=Sheaves.ring n m) U

abbrev chains : CochainComplex U.toScheme.Modules ℕ :=
  ((restrictTo U).mapHomologicalComplex _).obj (C n m)

abbrev restrictedRows : ShortComplex U.toScheme.Modules := (rows k i).map (restrictTo U)

theorem restricted_exact : (restrictedRows k i U).ShortExact :=
  (rows_exact k i).map_of_exact (restrictTo U)

def firstTerm : (chains U).X 0 ≅ raw U :=
  (restrictTo U).mapIso (start n m).symm.toModuleIso

def secondTerm (h : U ≤ isolated k i) : (chains U).X 1 ≅ residues k i U :=
  letI := read_iso k i U h
  asIso (readMap k i U)

theorem square_linear :
    (start n m).symm.toModuleIso.hom ≫ (rows k i).g =
      (C n m).d 0 1 ≫ ModuleCat.ofHom (readOne k i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨F,rfl⟩ := (start n m).surjective a
  change quotient k i ((start n m).symm (start n m F)) = readOne k i (diff n m F)
  rw [LinearEquiv.symm_apply_apply, readOne_diff]

theorem square :
    (firstTerm U).hom ≫ (restrictedRows k i U).g = (chains U).d 0 1 ≫ readMap k i U := by
  have h := congrArg (restrictTo U).map (square_linear k i)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

def isolatedTerms (h : U ≤ isolated k i) :
    chains U ≅ two (restrictedRows k i U).g :=
  identify (chains U) _ (firstTerm U) (secondTerm k i U h) (square k i U)
    (isolated_vanishing k i U h)

def clearTerms (h : U ≤ clear n m) :
    chains U ≅ two (0 : raw U ⟶ 0) :=
  identifyZero (chains U) (firstTerm U) (clear_vanishing U h)

def patchTerms :
    chains (patch k i) ≅ two (restrictedRows k i (patch k i)).g :=
  isolatedTerms k i (patch k i) (inf_le_left.trans inf_le_left)

def awayTerms :
    chains (clear n m) ≅ two (0 : raw (clear n m) ⟶ 0) :=
  clearTerms _ le_rfl


end IsoComm.V23.BaseOpen
