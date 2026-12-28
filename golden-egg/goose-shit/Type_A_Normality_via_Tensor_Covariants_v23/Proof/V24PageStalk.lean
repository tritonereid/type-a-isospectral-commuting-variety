import Proof.V24RingedPoint

/-! # Exact stalks for modules over the inverse image structure sheaf -/

noncomputable section
namespace IsoComm.V23.Page
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

open TopCat

variable {X : TopCat.{0}} (S : X.Sheaf RingCat.{0}) (x : X)

lemma forget_epi {M N : SheafOfModules.{0} S} (f : M ⟶ N) [Epi f] :
    Epi ((SheafOfModules.toSheaf S).map f) := by
  let F := PresheafOfModules.sheafification.{0} (𝟙 S.obj)
  let G := SheafOfModules.forget.{0} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)
  let H := SheafOfModules.toSheaf.{0} S
  have : PreservesFiniteColimits (F ⋙ H) :=
    inferInstanceAs (PreservesFiniteColimits
      (PresheafOfModules.toPresheaf S.obj ⋙ presheafToSheaf _ AddCommGrpCat.{0}))
  exact V19.Cech.Direct.epi_transfer F G H
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit) f

lemma forget_exact : (SheafOfModules.toSheaf.{0} S).PreservesHomology := by
  let H := SheafOfModules.toSheaf.{0} S
  have : H.PreservesEpimorphisms := ⟨fun f _ => forget_epi S f⟩
  apply Functor.preservesHomology_of_preservesEpis_and_kernels H

scoped instance stalk_additive : (Ringed.stalk S x).Additive where
  map_add := by
    intro M N f g
    ext z
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a z)
      ((SheafOfModules.toSheaf S ⋙ Upper.stalk x).map_add (f:=f) (g:=g))

scoped instance stalk_exact : (Ringed.stalk S x).PreservesHomology := by
  let H := SheafOfModules.toSheaf.{0} S
  let Z := Sheaf.forget Ab X ⋙ Presheaf.stalkFunctor _ x
  have : H.PreservesHomology := forget_exact S
  have : Z.PreservesHomology := Functor.preservesHomologyOfExact Z
  apply Functor.preservesHomology_of_map_exact
  intro C hc
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact (ShortComplex.ab_exact_iff_function_exact _).mp ((hc.map H).map Z)

scoped instance stalk_limits : PreservesFiniteLimits (Ringed.stalk S x) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

scoped instance stalk_colimits : PreservesFiniteColimits (Ringed.stalk S x) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

variable {Y W : Scheme.{0}} (i : W ⟶ Y) (w : W)

lemma atPoint_exact : (Ringed.atPoint i w).PreservesHomology := by
  unfold Ringed.atPoint
  infer_instance

end IsoComm.V23.Page
