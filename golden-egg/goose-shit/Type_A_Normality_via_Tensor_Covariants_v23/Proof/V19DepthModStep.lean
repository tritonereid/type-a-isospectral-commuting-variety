import Proof.V19DepthModDiagram

/-! # Functorial affine chart restriction and scalar extension -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {R S T : CommRingCat.{0}} {X Y : Scheme.{0}}

open Glued TensorProduct
namespace Diagram
variable {d : ℕ} {C : Atlas d} (M : C.scheme.Modules)
    {I J K : Finset (Fin d)}

lemma range (C : Atlas d) (h : I ⊆ J) (hI : I.Nonempty) (hJ : J.Nonempty) :
    C.chartMap J hJ ''ᵁ ⊤ ≤ C.chartMap I hI ''ᵁ ⊤ := by
  have := openInclusion C h hI
  exact range_mono (f:=CommRingCat.ofHom (C.step h)) (C.chart_comp h hI hJ)

lemma actual (h : I ⊆ J) (hI : I.Nonempty) (hJ : J.Nonempty) (x : obj M I) :
    ev M hJ (step M h x) = along M (range C h hI hJ) (ev M hI x) := by
  rw [step_apply M h hI hJ,openStep_apply]

lemma empty (hI : ¬ I.Nonempty) (x : obj M I) : x = 0 := by
  funext i
  exact (hI i.down).elim

lemma step_refl (x : obj M I) : step M (Finset.Subset.refl I) x = x := by
  by_cases hI : I.Nonempty
  · apply (ev M hI).injective
    rw [actual M _ hI hI]
    change M.presheaf.map (𝟙 _) _ = _
    rw [M.presheaf.map_id]
    rfl
  · exact (empty M hI _).trans (empty M hI x).symm

lemma step_trans (h : I ⊆ J) (k : J ⊆ K) (x : obj M I) :
    step M k (step M h x) = step M (h.trans k) x := by
  by_cases hI : I.Nonempty
  · have hJ := hI.mono h
    have hK := hJ.mono k
    apply (ev M hK).injective
    rw [actual M k hJ hK,actual M h hI hJ,actual M (h.trans k) hI hK]
    unfold along
    rw [← ConcreteCategory.comp_apply,← M.presheaf.map_comp]
    rfl
  · rw [empty M hI x,map_zero,map_zero,map_zero]

variable [M.IsQuasicoherent]

def scalarExtension (h : I ⊆ J) (hI : I.Nonempty) :
    letI := (C.step h).toAlgebra
    ((C.B J) ⊗[C.B I] obj M I) ≃ₗ[C.B J] obj M J := by
  letI := (C.step h).toAlgebra
  have := openInclusion C h hI
  exact (LinearEquiv.baseChange (C.B I) (C.B J) _ _ (ev M hI)).trans
    ((openTensor M (C.chart_comp h hI (hI.mono h))).trans (ev M (hI.mono h)).symm)

lemma scalarExtension_one (h : I ⊆ J) (hI : I.Nonempty) (x : obj M I) :
    letI := (C.step h).toAlgebra
    scalarExtension M h hI (1 ⊗ₜ[C.B I] x) = step M h x := by
  let := (C.step h).toAlgebra
  have := openInclusion C h hI
  apply (ev M (hI.mono h)).injective
  rw [step_apply M h hI (hI.mono h),scalarExtension,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.baseChange_tmul,
    openTensor_one]

end Diagram
end IsoComm.V19.Hilb.Affine
