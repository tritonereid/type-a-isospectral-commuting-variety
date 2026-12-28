import Proof.V23TorsionCycles

/-! # The colimit of Ext groups is the derived functor of torsion -/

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

variable {k l : Ix}

lemma extSystem_map (v : k ⟶ l) (x : Cyc I d (thick J k)) :
    (extSystem J M d).map v (toExt I d _ x) =
      toExt I d _ (preCycle I d (cover J v) x) :=
  preCycle_ext I d _ x

lemma compatible (v : k ⟶ l) (z : Ext (thick J k) M d) :
    ofExt J I d l ((extSystem J M d).map v z) = ofExt J I d k z := by
  obtain ⟨x,rfl⟩ := toExt_onto I d _ z
  erw [extSystem_map,ofExt_apply,ofExt_apply]
  rfl

def supportedCone : Cocone (extSystem J M d) where
  pt := ModuleCat.of R (supportedQuot J I d)
  ι :=
    { app k := ModuleCat.ofHom (ofExt J I d k)
      naturality := by
        intro k l v
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact compatible J I d v }

def readColim : colimit (extSystem J M d) ⟶ ModuleCat.of R (supportedQuot J I d) :=
  colimit.desc _ (supportedCone J I d)

lemma readColim_apply (k : Ix) (z : Ext (thick J k) M d) :
    readColim J I d (colimit.ι (extSystem J M d) k z) = ofExt J I d k z :=
  ConcreteCategory.congr_hom (colimit.ι_desc (supportedCone J I d) k) z

lemma readColim_onto : Function.Surjective (readColim J I d) := by
  intro z
  obtain ⟨x,rfl⟩ := (triple J I d).moduleCatToCycles.range.mkQ_surjective z
  obtain ⟨k,y,rfl⟩ := supportedCycle_surj J I d x
  refine ⟨colimit.ι (extSystem J M d) k (toExt I d _ y),?_⟩
  erw [readColim_apply,ofExt_apply]
  rfl

lemma common_order (k l : Ix) : ∃ j : Ix, Nonempty (k ⟶ j) ∧ Nonempty (l ⟶ j) :=
  ⟨IsFiltered.max k l,⟨IsFiltered.leftToMax k l⟩,⟨IsFiltered.rightToMax k l⟩⟩

lemma later_zero (x : Cyc I d (thick J k)) (h : finiteClass J I d k x = 0) :
    ∃ (j : Ix) (v : k ⟶ j), (extSystem J M d).map v (toExt I d _ x) = 0 := by
  obtain ⟨y,hy⟩ := (class_zero J I d (supportedCycle J I d k x)).mp h
  obtain ⟨l,g,rfl⟩ := atSeed_surj J y
  rw [atSeed_post] at hy
  obtain ⟨j,⟨v⟩,⟨w⟩⟩ := common_order k l
  refine ⟨j,v,?_⟩
  erw [extSystem_map,toExt_zero]
  refine ⟨cover J w ≫ g,atSeed_inj J ?_⟩
  rw [Category.assoc,atSeed_cover,hy]
  rfl

lemma readColim_inj : Function.Injective (readColim J I d) := by
  apply (injective_iff_map_eq_zero (readColim J I d).hom).mpr
  intro z hz
  obtain ⟨k,u,rfl⟩ := Concrete.colimit_exists_rep (extSystem J M d) z
  obtain ⟨x,rfl⟩ := toExt_onto I d (thick J k) u
  change readColim J I d (colimit.ι (extSystem J M d) k (toExt I d _ x)) = 0 at hz
  erw [readColim_apply,ofExt_apply] at hz
  obtain ⟨j,v,hv⟩ := later_zero J I d x hz
  exact (ConcreteCategory.congr_hom (colimit.w (extSystem J M d) v) (toExt I d _ x)).symm.trans
    ((congrArg (fun z => colimit.ι (extSystem J M d) j z) hv).trans (map_zero _))

def computed : colimit (extSystem J M d) ≅ ModuleCat.of R (supportedQuot J I d) :=
  (LinearEquiv.ofBijective (readColim J I d).hom
    ⟨readColim_inj J I d,readColim_onto J I d⟩).toModuleIso

/-- The natural finite-order representatives are evaluated on 1, using
any injective resolution. -/
def moduleVsDerived (J : Ideal R) (M : ModuleCat.{0} R) (d : ℕ) :
    (localCohomology J d).obj M ≅ ((torsion J).rightDerived d).obj M :=
  colimitObjIsoColimitCompEvaluation (diagram (idealPowersDiagram J) d) M ≪≫
    computed J (injectiveResolution M) d ≪≫ (rightHomology J (injectiveResolution M) d).symm

def derivedTorsion (J : Ideal R) (M : ModuleCat.{0} R) (d : ℕ) :
    localH J d (Q.obj (single 0 M)) ≃ₗ[R] ((torsion J).rightDerived d).obj M :=
  (toMathlib J M d).trans (moduleVsDerived J M d).toLinearEquiv

end IsoComm.V23.Support
