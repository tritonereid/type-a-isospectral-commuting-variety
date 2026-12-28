import Proof.V24AffAcyclic
import Proof.V19CxAffineShift
import Proof.V23GeometricAffineWide

/-! # The affine global section calculation as a quasi-isomorphism -/

noncomputable section
namespace IsoComm.V23.AffineDerived
open CategoryTheory CategoryTheory.Limits DerivedCategory
open Integral McKay
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 75000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]

open HomologicalComplex AlgebraicGeometry Scheme.Modules V19.Cech.Direct
variable (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def mapResolution {Z : C} (I : InjectiveResolution Z) : InjectiveResolution (F.obj Z) where
  cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
  injective n := F.injective_obj_of_injective (I.injective n)
  ι := (singleMapHomologicalComplex F (.up ℕ) 0).inv.app _ ≫
    (F.mapHomologicalComplex _).map I.ι
  quasiIso := by infer_instance

variable {R : CommRingCat.{0}} {M : (Spec R).Modules}
    [M.IsQuasicoherent] (I : InjectiveResolution M)

lemma affine_quasi :
    QuasiIso ((moduleSpecΓFunctor.mapHomologicalComplex _).map I.ι) := by
  let F := moduleSpecΓFunctor (R:=R)
  constructor
  intro i
  cases i with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (exact_zero I ⊤)
      · exact (ModuleCat.mono_iff_injective (F.map (I.ι.f 0))).mpr (mono_app (I.ι.f 0) ⊤)
    · exact F.map_zero _ _
    · exact F.map_zero _ _
    · change F.map (I.cocomplex.d 0 0) = 0
      rw [I.cocomplex.shape _ _ (by simp),Functor.map_zero]
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
      exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
        (exact_affine I ⊤ (isAffineOpen_top _) n)
    · apply HomologicalComplex.ExactAt.of_isZero
      exact F.map_isZero (isZero_single_obj_X (.up ℕ) 0 M (n+1) n.succ_ne_zero)

end IsoComm.V23.AffineDerived
