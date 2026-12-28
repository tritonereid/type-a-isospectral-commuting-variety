import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exact sheafification on an affine scheme -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 430000

variable {R : CommRingCat.{0}} {M N : ModuleCat.{0} R}

theorem sheaf_mono (f : M ⟶ N) [Mono f] : Mono (tilde.map f) where
  right_cancellation := by
    intro Z g h he
    ext U x
    have h' := congrArg (fun w : Z ⟶ tilde N => w.val.app (.op U) x) he
    apply Subtype.ext
    funext y
    apply IsLocalizedModule.map_injective y.val.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap y.val.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap y.val.asIdeal.primeCompl N) f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance)
    exact congrArg (fun v => v.val y) h'

instance exact_tilde (R : CommRingCat.{0}) : PreservesFiniteLimits (tilde.functor R) := by
  let F := tilde.functor R
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr ?_
  intro S hS
  have : Mono S.f := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
    inferInstance S hS).1,sheaf_mono S.f⟩

end IsoComm.V23.Affine
