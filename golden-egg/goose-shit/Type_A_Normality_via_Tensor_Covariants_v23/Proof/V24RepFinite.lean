import Proof.V24RepSplit
import Proof.V24RepWeight

/-! # Locally finite rational GL representations and restriction -/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W}

lemma regular_finite {F : Mat n ℂ → W} (h : Regular ℂ F) :
    ∃ U : Submodule ℂ W, U.FG ∧ ∀ M, F M ∈ U := by
  induction h with
  | term a z =>
    exact ⟨_,Submodule.fg_span_singleton z,fun M =>
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨U,hu,hU⟩ := h₁
    obtain ⟨V,hv,hV⟩ := h₂
    exact ⟨U ⊔ V,hu.sup hv,fun M =>
      Submodule.mem_sup.mpr ⟨_,hU M,_,hV M,rfl⟩⟩

def cyclic (ρ : Rep n W) (x : W) :=
  Submodule.span ℂ (Set.range fun g => ρ g x)

lemma cyclic_mem (ρ : Rep n W) (x : W) : x ∈ cyclic ρ x :=
  Submodule.subset_span ⟨1,by simp⟩

lemma cyclic_stable (ρ : Rep n W) (x : W) : Stable ρ (cyclic ρ x) := by
  intro g
  have le : cyclic ρ x ≤ (cyclic ρ x).comap (ρ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨g*k,by simp⟩
  exact fun _ hy => le hy

theorem locally_finite (h : IsRational ρ) (x : W) : FiniteDimensional ℂ (cyclic ρ x) := by
  obtain ⟨r,F,hF,hf⟩ := h x
  obtain ⟨U,hu,hU⟩ := regular_finite hF
  have le : cyclic ρ x ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact (U.smul_mem_iff (pow_ne_zero r g.det_ne_zero)).mp (hf g ▸ hU g.val)
  have := Module.Finite.of_fg hu
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

theorem finite_simple (h : IsRational ρ) (hi : Irreducible ρ) :
    FiniteDimensional ℂ W := by
  have := hi.1
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  have ht := (hi.2 _ (cyclic_stable ρ x)).resolve_left fun he =>
    hx (show x ∈ (⊥ : Submodule ℂ W) from he ▸ cyclic_mem ρ x)
  have := locally_finite h x
  exact Module.Finite.of_surjective (cyclic ρ x).subtype
    fun y => ⟨⟨y,by rw [ht]; trivial⟩,rfl⟩

variable {U : Submodule ℂ W}

def onSub (hU : Stable ρ U) : Rep n U where
  toFun g := (ρ g).restrict (hU g ·)
  map_one' := by ext; simp
  map_mul' g k := by ext; simp

lemma sub_rational (h : IsRational ρ) (hU : Stable ρ U) : IsRational (onSub hU) :=
  fun x => Rational.of_embed U.subtype U.subtype_injective (h x.val)

lemma stable_sum {V : Submodule ℂ W} (hU : Stable ρ U) (hV : Stable ρ V) :
    Stable ρ (U ⊔ V) := by
  intro g x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,hU g _ hy,_,hV g _ hz,(map_add (ρ g) y z).symm⟩

end IsoComm.V23.RationalGL
