import Proof.V23SupportKernel
import Mathlib.Algebra.Category.ModuleCat.Injective

/-! # Clearing denominators for an injective module with prescribed support -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {R : CommRingCat.{0}} [IsNoetherianRing R] (M : ModuleCat.{0} R) [Injective M]

omit [IsNoetherianRing R] in
lemma lift_via_kernel {A : Type} [AddCommGroup A] [Module R A]
    (f : A →ₗ[R] R) (g : A →ₗ[R] M) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ F : R →ₗ[R] M, ∀ a, F (f a) = g a := by
  have hI : Module.Injective R M := Module.injective_module_of_injective_object R M
  let J := LinearMap.ker f
  obtain ⟨F,hF⟩ := hI.out (J.liftQ f le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (J.liftQ g h)
  exact ⟨F,fun a => hF (J.mkQ a)⟩

lemma stabilize (J : Ideal R) (r : R) :
    ∃ d : ℕ, ∀ (m : ℕ) (a : R), a * r^(d + m) ∈ J → a * r^d ∈ J := by
  let H : ℕ →o Ideal R :=
    { toFun := fun k => Submodule.comap (LinearMap.toSpanSingleton R R (r^k)) J
      monotone' := by
        intro i j hij a ha
        change a * r^i ∈ J at ha
        change a * r^j ∈ J
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
        rw [pow_add,← mul_assoc]
        exact Ideal.mul_mem_right _ _ ha }
  obtain ⟨d,hd⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance H
  exact ⟨d,fun m a h => (hd _ (d.le_add_right m)).ge h⟩

theorem division (J : Ideal R) (x : M) (r : R) (k m : ℕ)
    (h : ∀ a ∈ J, (a * r^k) • x = 0) :
    ∃ (y : M) (l : ℕ), (∀ a ∈ J, a • y = 0) ∧ r^(l+m) • y = r^l • x := by
  obtain ⟨d,hd⟩ := stabilize J r
  let f : R × J →ₗ[R] R :=
    (LinearMap.toSpanSingleton R R (r^(d+k+m))).coprod J.subtype
  let g : R × J →ₗ[R] M :=
    (LinearMap.toSpanSingleton R M (r^(d+k) • x)).coprod 0
  have hg : LinearMap.ker f ≤ LinearMap.ker g := by
    rintro ⟨a,b⟩ hb
    change a * r^(d+k+m) + b.val = 0 at hb
    change a • (r^(d+k) • x) + (0 : M) = 0
    rw [add_zero, pow_add, mul_smul, smul_smul, smul_smul]
    apply h
    apply hd (k+m)
    rw [← add_assoc, eq_neg_of_add_eq_zero_left hb]
    exact J.neg_mem b.property
  obtain ⟨F,hF⟩ := lift_via_kernel M f g hg
  have he (a : R) : a • F 1 = F a := by rw [← map_smul,smul_eq_mul,mul_one]
  refine ⟨F 1,d+k,fun a ha => ?_,?_⟩
  · rw [he]
    simpa [f,g] using hF (0,⟨a,ha⟩)
  · rw [he]
    simpa [f,g] using hF (1,0)

end IsoComm.V23.Support
