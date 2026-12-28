import Proof.V24LayerChain

/-! # Detecting maps on the complement of the reduced layer -/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

open Support Restriction

lemma factor_previous (V : (stage n m r).Opens) (h : V = previous n m r) :
    ∃ e : stage n m (r-1) ≅ V.toScheme, e.hom ≫ V.ι = go n m (Nat.sub_le r 1) := by
  subst V
  refine ⟨(previousIso n m r).symm,?_⟩
  rw [Iso.symm_hom,← previous_factor, Iso.inv_hom_id_assoc]

abbrev prevIso (n m r : ℕ) :=
  Classical.choose (factor_previous (n:=n) (m:=m) (r:=r) _ compl)

lemma factor :
    (prevIso n m r).hom ≫ (Ringed.complement (inc n m r)).ι =
      go n m (Nat.sub_le r 1) :=
  Classical.choose_spec (factor_previous _ compl)

def lowerIso (n m r : ℕ) (k : Kind) :
    (res (prevIso n m r).hom).obj (partialObject n m r k) ≅ term n m (r-1) k :=
  successive _ _ (term n m r k) factor ≪≫ stepIso _ _ _ k

abbrev test (n m r : ℕ) :=
  go n m (Nat.zero_le (r-1)) ≫ (prevIso n m r).hom

theorem detect_previous (n m r : ℕ) (k l : Kind) :
    Function.Injective (fun f : partialObject n m r k ⟶ partialObject n m r l =>
      (res (test n m r)).map f) := by
  intro f g h
  apply (Restriction.of_iso (prevIso n m r) _ _).mp
  apply Restriction.transport (res (go n m (Nat.zero_le (r-1))))
    (lowerIso n m r k) (lowerIso n m r l) (detect n m (r-1) k l)
  exact (composite _ _ f g).mp h

variable {k l : Kind}

abbrev compare (n m r : ℕ) : term n m r .covariants ≅ term n m r .transform :=
  (onOpen (U n m r)).mapIso (comparison n m)

def Normalized (e : term n m r k ≅ term n m r l)
    (v : partialObject n m r k ≅ partialObject n m r l) : Prop :=
  (res (test n m r)).map v.hom =
    (res (test n m r)).map ((forgetLayer n m r).map e.hom)

theorem obstruction_vanishes (hr : 2 ≤ r) (e : term n m r k ≅ term n m r l)
    (v : partialObject n m r k ≅ partialObject n m r l) (h : Normalized e v) :
    obstruction hr v.hom = 0 ∧ obstruction hr v.inv = 0 := by
  have hv : (forgetLayer n m r).mapIso e = v :=
    Iso.ext (detect_previous n m r k l h).symm
  exact (extension_iff hr v).mpr ⟨e,hv,fun w hw => Iso.ext
    (Support.restriction_injective _ (separated n m hr k l)
      (congrArg Iso.hom (hw.trans hv.symm)))⟩

theorem normalized_extension (hr : 2 ≤ r)
    (v : partialObject n m r .covariants ≅ partialObject n m r .transform)
    (h : Normalized (compare n m r) v) :
    obstruction hr v.hom = 0 ∧ obstruction hr v.inv = 0 ∧
      ∃! e : term n m r .covariants ≅ term n m r .transform, (forgetLayer n m r).mapIso e = v := by
  have hv := obstruction_vanishes hr _ v h
  exact ⟨hv.1,hv.2,(extension_iff hr _).mp hv⟩

end IsoComm.V23.Layers
