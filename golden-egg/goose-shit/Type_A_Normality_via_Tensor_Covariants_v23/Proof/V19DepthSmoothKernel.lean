import Proof.V19DepthSmoothLift
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Testing the cotangent complex at closed points -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

open Algebra TensorProduct

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable (P : Algebra.Extension k A)

lemma lies_in_square (f : A →ₐ[k] k) (x : P.ker)
    (hx : P.cotangentComplex (.mk x) = 0) :
    x.val ∈ upstairs P.Ring f ^ 2 := by
  let g := f.comp (IsScalarTower.toAlgHom k P.Ring A)
  let : Module A (point g).Cotangent := Module.compHom _ f.toRingHom
  have : IsScalarTower P.Ring A (point g).Cotangent := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change g r • v = r • v
    have h := Ideal.Cotangent.smul_eq_zero_of_mem (center g r).property v
    rw [center_val,sub_smul,algebraMap_smul] at h
    exact (sub_eq_zero.mp h).symm
  have hx' : x.val ∈ point g := by
    change f (algebraMap P.Ring A x.val) = 0
    rw [show algebraMap P.Ring A x.val = 0 from x.property,map_zero]
  change x.val ∈ point g ^ 2
  apply ((point g).toCotangent_eq_zero ⟨x.val,hx'⟩).mp
  have h := congrArg ((atPoint g).liftKaehlerDifferential.liftBaseChange A) hx
  rw [P.cotangentComplex_mk,LinearMap.liftBaseChange_one_tmul,
    Derivation.liftKaehlerDifferential_comp_D,map_zero] at h
  exact (atPoint_eq g ⟨_,hx'⟩).symm.trans h

lemma from_product (f : A →ₐ[k] k) (x : P.ker) (hx : x.val ∈ upstairs P.Ring f * P.ker) :
    Extension.Cotangent.mk (P := P) x ∈ point f • (⊤ : Submodule A P.Cotangent) := by
  have h : x.val ∈ (upstairs P.Ring f • (⊤ : Submodule P.Ring P.ker)).map P.ker.subtype := by
    rw [Submodule.map_smul'',Submodule.map_subtype_top,smul_eq_mul]
    exact hx
  obtain ⟨y,hy,he⟩ := h
  have e : y = x := Subtype.ext he
  subst x
  refine Submodule.smul_induction_on hy (fun r hr z _ => ?_) (fun u v hu hv => ?_)
  · rw [map_smul]
    rw [← IsScalarTower.algebraMap_smul A r (Extension.Cotangent.mk (P := P) z)]
    exact Submodule.smul_mem_smul (show algebraMap P.Ring A r ∈ point f from hr)
      (Submodule.mem_top)
  · rw [map_add]
    exact Submodule.add_mem _ hu hv

lemma cotangent_at [CharZero k] [IsNoetherianRing A] [IsNoetherianRing P.Ring]
    [Module.Projective P.Ring Ω[P.Ring⁄k]] [Module.Projective A Ω[A⁄k]]
    (f : A →ₐ[k] k) (x : P.Cotangent) (hx : P.cotangentComplex x = 0) :
    x ∈ point f • (⊤ : Submodule A P.Cotangent) := by
  obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective x
  exact from_product P f x (equations P.algebraMap_surjective f x.val x.property
    (lies_in_square P f x hx))

end IsoComm.V19.Hilb.Smooth
