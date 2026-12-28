import Proof.Fiber
import Proof.V24Entries

/-! # Polynomial matrix coefficients of a rational representation

We prove the representation-theoretic input to Lemma 1.3 independently
of the direct orbit proof of that lemma. First give all coefficients of
a functional a common power of the determinant as denominator.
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

abbrev G (n : ℕ) := GL (Fin n) ℂ

abbrev Rep (n : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] :=
  G n →* Module.End ℂ W

def IsRational (ρ : Rep n W) : Prop := ∀ x, Rational (fun g => ρ g x)

def Central (ρ : Rep n W) : Prop :=
  ∀ (g : G n) (t : ℂ), g.val = t • (1 : Mat n ℂ) → ∀ x, ρ g x = x

def Stable (ρ : Rep n W) (U : Submodule ℂ W) : Prop :=
  ∀ (g : G n) (x : W), x ∈ U → ρ g x ∈ U

def Irreducible (ρ : Rep n W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule ℂ W, Stable ρ U → U = ⊥ ∨ U = ⊤

lemma sum_rational {ι : Type} (s : Finset ι) (u : ι → G n → W)
    (h : ∀ i, Rational (u i)) : Rational (fun g => ∑ i ∈ s, u i g) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Rational.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {ρ : Rep n W}

theorem dual_orbit [FiniteDimensional ℂ W] (h : IsRational ρ) (φ : Dual ℂ W) :
    Rational (fun g => (ρ g).dualMap φ) := by
  let b := Module.finBasis ℂ W
  let u := fun i (g : G n) => φ (ρ g (b i)) • b.coord i
  have hu : ∀ i, Rational (u i) := fun i =>
    ((h (b i)).post φ).post (LinearMap.toSpanSingleton ℂ _ (b.coord i))
  have he : (fun g => (ρ g).dualMap φ) = (fun g => ∑ i, u i g) := by
    funext g
    apply b.ext
    intro j
    simp [u,LinearMap.sum_apply,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  rw [he]
  exact sum_rational _ _ hu

def detDual (ρ : Rep n W) (r : ℕ) (g : G n) : Module.End ℂ (Dual ℂ W) :=
  g.val.det ^ r • (ρ g).dualMap

lemma detDual_mul (ρ : Rep n W) (r : ℕ) (g h : G n) (φ : Dual ℂ W) :
    detDual ρ r (g*h) φ = detDual ρ r h (detDual ρ r g φ) := by
  ext x
  simp [detDual,det_mul,mul_pow,smul_smul,mul_assoc]

theorem coefficients [FiniteDimensional ℂ W] (h : IsRational ρ) (φ : Dual ℂ W) :
    ∃ (r : ℕ) (F : Mat n ℂ → Dual ℂ W), Regular ℂ F ∧
      (∀ g : G n, F g.val = detDual ρ r g φ) ∧
      ∀ (g : G n) (M : Mat n ℂ), F (M * g.val) = detDual ρ r g (F M) := by
  obtain ⟨r,F,hF,hf⟩ := dual_orbit h φ
  refine ⟨r,F,hF,hf,fun g M => ?_⟩
  apply Regular.ext_GL (hF.pre (LinearMap.mulRight ℂ g.val)) (hF.post (detDual ρ r g)) _ M
  intro u
  change F (u*g).val = detDual ρ r g (F u.val)
  rw [hf,hf]
  exact detDual_mul ρ r u g φ

end IsoComm.V23.RationalGL
