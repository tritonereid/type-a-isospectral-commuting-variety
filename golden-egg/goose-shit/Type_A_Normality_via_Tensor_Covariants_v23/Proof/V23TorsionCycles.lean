import Proof.V23ExtCycle

/-! # A representative at finite order gives a supported cocycle -/

noncomputable section
namespace IsoComm.V23.Support
open V19 V19.Hyper CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open DerivedCategory localCohomology Opposite CochainComplex.HomComplex
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
variable {R : Type} [CommRing R] (J : Ideal R) {M N : ModuleCat.{0} R}
  (I : InjectiveResolution M) (d : ℕ)

abbrev supportedComplex := ((torsion J).mapHomologicalComplex _).obj I.cocomplex

abbrev triple := (supportedComplex J I).sc' (d-1) d (d+1)

abbrev supportedCycles := LinearMap.ker (triple J I d).g.hom

abbrev supportedQuot := (supportedCycles J I d) ⧸ (triple J I d).moduleCatToCycles.range

def quotientClass : supportedCycles J I d →ₗ[R] supportedQuot J I d :=
  (triple J I d).moduleCatToCycles.range.mkQ

def rightHomology :
    ((torsion J).rightDerived d).obj M ≅ ModuleCat.of R (supportedQuot J I d) :=
  I.isoRightDerivedObj (torsion J) d ≪≫
    (supportedComplex J I).homologyIsoSc' (d-1) d (d+1)
      (by cases d <;> simp) (by simp) ≪≫ (triple J I d).moduleCatHomologyIso

lemma supported_iff (x : (torsion J).obj (I.cocomplex.X d)) :
    x ∈ supportedCycles J I d ↔ (torsion J).map (I.cocomplex.d d (d+1)) x = 0 := Iff.rfl

lemma class_zero (x : supportedCycles J I d) :
    quotientClass J I d x = 0 ↔ ∃ y : (torsion J).obj (I.cocomplex.X (d-1)),
      (torsion J).map (I.cocomplex.d (d-1) d) y = x.val := by
  rw [quotientClass,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨y,hy⟩ => ⟨y,congrArg Subtype.val hy⟩,fun ⟨y,hy⟩ => ⟨y,Subtype.ext hy⟩⟩

variable (k : Ix)
def supportedCycle : Cyc I d (thick J k) →ₗ[R] supportedCycles J I d where
  toFun f := ⟨atSeed J k _ f.val,by
    rw [supported_iff,atSeed_post,(cyc_iff I d _).mp f.property,map_zero]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma supportedCycle_surj (x : supportedCycles J I d) :
    ∃ (k : Ix) (f : Cyc I d (thick J k)), supportedCycle J I d k f = x := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨j,f,rfl⟩ := atSeed_surj J x
  rw [supported_iff,atSeed_post] at hx
  have he : f ≫ I.cocomplex.d d (d+1) = 0 := atSeed_inj J (hx.trans (map_zero _).symm)
  exact ⟨j,⟨f,he⟩,rfl⟩

def finiteClass : Cyc I d (thick J k) →ₗ[R] supportedQuot J I d :=
  (quotientClass J I d).comp (supportedCycle J I d k)

lemma kernel_le : LinearMap.ker (toExt I d (thick J k)) ≤ LinearMap.ker (finiteClass J I d k) := by
  intro x hx
  obtain ⟨g,hg⟩ := (toExt_zero I d x).mp hx
  apply (class_zero J I d _).mpr
  exact ⟨atSeed J k _ g, by rw [atSeed_post,hg];rfl⟩

def ofExt : Ext (thick J k) M d →ₗ[R] supportedQuot J I d :=
  LinearMap.liftOfSurjective (toExt_onto I d _) ⟨_,kernel_le J I d k⟩

theorem ofExt_apply (x : Cyc I d (thick J k)) :
    ofExt J I d k (toExt I d _ x) = finiteClass J I d k x :=
  LinearMap.equivOfSurjective_apply _ _

end IsoComm.V23.Support
