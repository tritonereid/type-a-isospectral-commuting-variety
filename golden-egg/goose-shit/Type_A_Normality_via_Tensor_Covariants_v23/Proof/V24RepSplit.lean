import Proof.V24RepAdjoint

/-! # Complete reducibility of finite-dimensional rational GL representations

The annihilator of a stable submodule in the compatible positive
form gives a stable complement. The proof is algebraic.
-/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W} [FiniteDimensional ℂ W]
variable (B : Form W) (U : Submodule ℂ W)

def evaluations : W →ₗ[ℂ] (Fin (finrank ℂ U) → ℂ) :=
  LinearMap.pi fun j => B (Module.finBasis ℂ U j).val

lemma kernel (y : W) :
    y ∈ LinearMap.ker (evaluations B U) ↔ ∀ x : W, x ∈ U → B x y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro he x hx
    let b := Module.finBasis ℂ U
    have h (i) : B (b i).val y = 0 := congrFun he i
    let u : U := ⟨x,hx⟩
    change B (U.subtype u) y = 0
    rw [← b.sum_repr u, map_sum, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero (fun i _ => by
      rw [map_smul, map_smulₛₗ,LinearMap.smul_apply,show U.subtype (b i) = (b i).val from rfl,
        h,smul_zero])
  · intro h
    funext i
    exact h _ (Module.finBasis ℂ U i).property

theorem split (h : IsRational ρ) (hU : Stable ρ U) :
    ∃ V : Submodule ℂ W, Stable ρ V ∧ IsCompl U V := by
  obtain ⟨A,ha,_,hd⟩ := positive h U
  let F := evaluations A U
  have hz (x : W) (hx : x ∈ U) (he : x ∈ LinearMap.ker F) : x = 0 :=
    hd x hx ((kernel A U x).mp he x hx)
  have hinj : Function.Injective (F.comp U.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro u hu
    change u = 0
    exact Subtype.ext (hz u u.property hu)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  refine ⟨LinearMap.ker F,?_,⟨Submodule.disjoint_def.mpr hz,?_⟩⟩
  · intro g y hy
    refine (kernel A U _).mpr (fun x hx => ?_)
    rw [← ha]
    exact (kernel A U _).mp hy _ (hU _ x hx)
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    obtain ⟨u,hu⟩ := hs (F x)
    refine Submodule.mem_sup.mpr ⟨u,u.property,x-u.val,LinearMap.mem_ker.mpr ?_,by abel⟩
    exact (map_sub F _ _).trans (sub_eq_zero.mpr hu.symm)

end IsoComm.V23.RationalGL
