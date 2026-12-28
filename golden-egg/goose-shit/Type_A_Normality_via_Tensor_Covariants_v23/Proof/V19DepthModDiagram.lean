import Proof.V19DepthModAffine
import Proof.V19DepthOpenDiagram

/-! # Sections of a finite locally free sheaf on an affine atlas -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open Glued
namespace Diagram
variable {d : ℕ} {C : Atlas d} (M : C.scheme.Modules)
    {I J K : Finset (Fin d)}

/-- The empty intersection index contributes the zero module. Only nonempty
index sets enter the ordinary, unaugmented Čech complex. -/
def obj (I : Finset (Fin d)) : ModuleCat (C.B I) :=
  ModuleCat.of (C.B I) ((i : PLift I.Nonempty) → Sec (C.chartMap I i.down) M)

def ev (hI : I.Nonempty) : obj M I ≃ₗ[C.B I] Sec (C.chartMap I hI) M where
  toFun x := x ⟨hI⟩
  invFun x _ := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


private lemma sub (I : Finset (Fin d)) (hI : ¬ I.Nonempty) :
    Subsingleton (obj M I) := by
  refine ⟨fun x y => ?_⟩
  funext i
  exact (hI i.down).elim

instance [M.IsLocallyFree] [M.IsFiniteType] (I : Finset (Fin d)) :
    Module.Finite (C.B I) (obj M I) := by
  by_cases hI : I.Nonempty
  · have := (affine_projective M (C.chartMap I hI)).1
    exact Module.Finite.equiv (ev M hI).symm
  · have := sub M I hI
    infer_instance

instance [M.IsLocallyFree] [M.IsFiniteType] (I : Finset (Fin d)) :
    Module.Projective (C.B I) (obj M I) := by
  by_cases hI : I.Nonempty
  · have := (affine_projective M (C.chartMap I hI)).2
    exact Module.Projective.of_equiv' (ev M hI).symm
  · have := sub M I hI
    infer_instance

lemma openInclusion (C : Atlas d) (h : I ⊆ J) (hI : I.Nonempty) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (C.step h))) :=
  C.incl_open h ⟨_,hI.choose_spec⟩

def step (h : I ⊆ J) : obj M I →ₛₗ[C.step h] obj M J := by
  by_cases hI : I.Nonempty
  · have := openInclusion C h hI
    exact (ev M (hI.mono h)).symm.toLinearMap.comp
      ((openStep M (f:=CommRingCat.ofHom (C.step h))
        (C.chart_comp h hI (hI.mono h))).comp (ev M hI).toLinearMap)
  · exact 0

lemma step_apply (h : I ⊆ J) (hI : I.Nonempty) (hJ : J.Nonempty) (x : obj M I) :
    letI := openInclusion C h hI
    ev M hJ (step M h x) =
      openStep M (f:=CommRingCat.ofHom (C.step h)) (C.chart_comp h hI hJ) (ev M hI x) := by
  unfold step
  rw [dite_eq_left hI]
  rfl

end Diagram
end IsoComm.V19.Hilb.Affine
