import Proof.V23GeometricLiftAffine
import Proof.V23Tilde
import Proof.V23McKayWide
import Mathlib.RingTheory.Finiteness.Finsupp
import Proof.V19DepthModOpen

/-!
# Kernels, cokernels and extensions of coherent sheaves on affine opens
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules Cech.Direct IsoComm.V19.Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

section Restriction
variable {X Y : Scheme.{0}} (a : X ⟶ Y) [IsOpenImmersion a]

lemma restrict_mono {M N : Y.Modules} (f : M ⟶ N) [Mono f] :
    Mono ((restrictFunctor a).map f) where
  right_cancellation := by
    intro Z g h e
    ext V x
    apply mono_app f (a ''ᵁ V)
    exact congrArg (fun w : Z ⟶ N.restrict a => w.val.app (.op V) x) e

instance restrict_add : (restrictFunctor a).Additive where
  map_add := by intros; rfl

instance restrict_exact : PreservesFiniteLimits (restrictFunctor a) := by
  have := (restrictAdjunction a).isLeftAdjoint
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr ?_
  intro S h
  have := h.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (restrictFunctor a)).mp
    inferInstance S h).1,restrict_mono a S.f⟩

end Restriction

variable {R : CommRingCat.{0}}

instance sections_add : (moduleSpecΓFunctor (R:=R)).Additive where
  map_add := by intros; rfl

def affCoherent (R : CommRingCat.{0}) : ObjectProperty (Spec R).Modules :=
  fun M => M.IsQuasicoherent ∧ Module.Finite R (sect M)

namespace affCoherent

variable {M N : (Spec R).Modules}

lemma of_iso (e : M ≅ N) (hM : affCoherent R M) : affCoherent R N := by
  have := hM.2
  exact ⟨(SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e hM.1,
    Module.Finite.equiv (moduleSpecΓFunctor.mapIso e).toLinearEquiv⟩

lemma of_tilde (L : ModuleCat.{0} R) [Module.Finite R L] :
    affCoherent R ((tilde.functor R).obj L) := by
  refine ⟨inferInstance,?_⟩
  let e : L ≅ sect (tilde L) := asIso (tilde.adjunction.unit.app L)
  exact Module.Finite.equiv e.toLinearEquiv

private lemma commute (f : M ⟶ N) :
    (tilde.functor R).map (moduleSpecΓFunctor.map f) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ f :=
  fromTildeΓNatTrans.naturality f

lemma ker [IsNoetherianRing R] (f : M ⟶ N) (hM : affCoherent R M) (hN : affCoherent R N) :
    affCoherent R (kernel f) := by
  have := hM.1
  have := hN.1
  have := hM.2
  let g := moduleSpecΓFunctor.map f
  have : Module.Finite R ↥(kernel g) := Module.Finite.of_injective (kernel.ι g).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact of_iso ((PreservesKernel.iso (tilde.functor R) g) ≪≫
    kernel.mapIso _ f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ) (commute f)) (of_tilde _)

lemma coker (f : M ⟶ N) (hM : affCoherent R M) (hN : affCoherent R N) :
    affCoherent R (cokernel f) := by
  have := hM.1
  have := hN.1
  have := hN.2
  let g := moduleSpecΓFunctor.map f
  have : Module.Finite R ↥(cokernel g) := Module.Finite.of_surjective (cokernel.π g).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  exact of_iso ((PreservesCokernel.iso (tilde.functor R) g) ≪≫
    cokernel.mapIso _ f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ) (commute f)) (of_tilde _)

variable {S : ShortComplex (Spec R).Modules}

lemma sections_exact (h : S.ShortExact) [S.X₁.IsQuasicoherent] :
    (S.map moduleSpecΓFunctor).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    (exact_app h ⊤)
  mono_f := by
    have := h.mono_f
    exact (ModuleCat.mono_iff_injective _).mpr (mono_app S.f ⊤)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (onto_of_qc h ⊤ (isAffineOpen_top _))

lemma extension (h : S.ShortExact) (h₁ : affCoherent R S.X₁) (h₃ : affCoherent R S.X₃) :
    affCoherent R S.X₂ := by
  have := h₁.1
  have := h₃.1
  have hs := sections_exact h
  have ht := hs.map_of_exact (tilde.functor R)
  let φ : (S.map moduleSpecΓFunctor).map (tilde.functor R) ⟶ S :=
    ⟨S.X₁.fromTildeΓ,S.X₂.fromTildeΓ,S.X₃.fromTildeΓ,(commute S.f).symm,(commute S.g).symm⟩
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso S.X₁.fromTildeΓ)
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso S.X₃.fromTildeΓ)
  refine ⟨(isQuasicoherent_iff_isIso_fromTildeΓ _).mpr ?_,?_⟩
  · exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ ht h
  · have := h₁.2
    have := h₃.2
    exact Module.Finite.of_exact (f:=(moduleSpecΓFunctor.map S.f).hom)
      (g:=(moduleSpecΓFunctor.map S.g).hom) (exact_app h ⊤)
      (onto_of_qc h ⊤ (isAffineOpen_top _))

end affCoherent
end IsoComm.V19.Hilb.Geometric
