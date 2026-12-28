import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.Ring

/-! # Tangent vectors of rational points as universal derivations -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable (f : A →ₐ[k] k)

abbrev point := RingHom.ker f.toRingHom

def center : A →ₗ[k] point f :=
  (LinearMap.id - (Algebra.linearMap k A).comp f.toLinearMap).codRestrict ((point f).restrictScalars k)
    (fun a => RingHom.mem_ker.mpr (show f (a - algebraMap k A (f a)) = 0 by simp))

lemma center_val (a : A) : (center f a).val = a - algebraMap k A (f a) := rfl

def atPoint : Derivation k A (point f).Cotangent :=
  Derivation.mk' (((point f).toCotangent.restrictScalars k).comp (center f)) (by
    intro a b
    change (point f).toCotangent _ = a • (point f).toCotangent _ + b • (point f).toCotangent _
    rw [← map_smul (point f).toCotangent a,← map_smul (point f).toCotangent b,← map_add (point f).toCotangent,Ideal.toCotangent_eq]
    have h : (center f a).val * (center f b).val ∈ point f ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (center f a).property (center f b).property
    convert (point f ^ 2).neg_mem h using 1
    simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,center_val,map_mul,smul_eq_mul]
    ring)

lemma atPoint_eq (x : point f) : atPoint f x.val = (point f).toCotangent x := by
  have h : center f x.val = x := by
    apply Subtype.ext
    rw [center_val,show f x.val = 0 from x.property,map_zero,sub_zero]
  exact congrArg _ h

lemma lift_point [Module.Projective A Ω[A⁄k]] :
    ∃ δ : Derivation k A (point f), ∀ x ∈ point f, x - (δ x).val ∈ point f ^ 2 := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (point f).toCotangent
    (atPoint f).liftKaehlerDifferential (point f).toCotangent_surjective
  refine ⟨g.compDer (D k A),?_⟩
  intro x hx
  apply ((point f).toCotangent_eq (x := ⟨x,hx⟩) (y := g (D k A x))).mp
  rw [← atPoint_eq,← LinearMap.comp_apply,hg,Derivation.liftKaehlerDifferential_comp_D]

end IsoComm.V19.Hilb.Smooth
