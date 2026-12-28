import Proof.V23Null
import Proof.V23LocalSupportTransfer
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Vanishing of derived sections with support on bounded below complexes

A cycle killed by a power of the ideal defines a map from a thickening of
the closed subscheme. If its class dies in the filtered colimit then a
larger thickening supplies a primitive killed by a power of the same ideal.
-/

noncomputable section
namespace IsoComm.V23.Support
open CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 105000
variable {R : Type} [CommRing R] (J : Ideal R)

theorem torsion_exact (K : CochainComplex (ModuleCat.{0} R) ℤ) [K.IsKInjective] (a : ℤ)
    (hz : IsZero (localH J a (Q.obj K))) :
    (((torsion J).mapHomologicalComplex _).obj K).ExactAt a := by
  rw [HomologicalComplex.exactAt_iff' _ (a-1) a (a+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro z ez
  obtain ⟨k,f,rfl⟩ := atSeed_surj J (M:=K.X a) z
  have hf : f ≫ K.d a (a+1) = 0 := by
    apply atSeed_inj J
    rw [map_zero,← atSeed_post]
    exact ez
  obtain ⟨l,u,g,hg⟩ := dies J K a hz f hf
  refine ⟨atSeed J l (K.X (a-1)) g,?_⟩
  exact (atSeed_post J g (K.d (a-1) a)).trans
    ((congrArg (atSeed J l (K.X a)) hg).trans (atSeed_cover J f u))

def localIso (a : ℤ) {X Y : D R} (e : X ≅ Y) : localH J a X ≅ localH J a Y :=
  HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (tests J a).op ((linearYoneda R (D R)).mapIso e))

theorem derived_torsion_zero (Y : DerivedCategory.Plus (ModuleCat.{0} R)) (a : ℤ)
    (hz : IsZero (localH J a Y.obj)) :
    IsZero ((homologyFunctor _ a).obj
      (DerivedCategory.Plus.ι.obj ((torsion J).rightDerivedFunctorPlus.obj Y))) := by
  obtain ⟨b,hb⟩ := Y.property
  have : Y.IsGE b := (DerivedCategory.Plus.isGE_ι_obj_iff Y b).mp hb
  obtain ⟨L,hl,⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso Y b
  let K := (InjectiveObject.ι (ModuleCat.{0} R)).mapCochainComplexPlus.obj L
  have : K.obj.IsStrictlyGE b :=
    (L.obj.isStrictlyGE_mapHomologicalComplex_obj_iff (InjectiveObject.ι _) b).mpr hl
  have : ∀ i, Injective (K.obj.X i) := fun i => (L.obj.X i).property
  have : K.obj.IsKInjective := CochainComplex.isKInjective_of_injective _ b
  let u := (torsion J).rightDerivedFunctorPlusUnit.app K
  let d : DerivedCategory.Plus.ι.obj ((torsion J).rightDerivedFunctorPlus.obj Y) ≅
      Q.obj (((torsion J).mapHomologicalComplex _).obj K.obj) :=
    DerivedCategory.Plus.ι.mapIso (((torsion J).rightDerivedFunctorPlus.mapIso e.symm) ≪≫
      (asIso u).symm)
  have ht : IsZero (localH J a (Q.obj K.obj)) :=
    hz.of_iso (localIso J a (DerivedCategory.Plus.ι.mapIso e))
  exact (torsion_exact J K.obj a ht).isZero_homology.of_iso
    ((homologyFunctor _ a).mapIso d ≪≫ (homologyFunctorFactors _ a).app _)

end IsoComm.V23.Support
