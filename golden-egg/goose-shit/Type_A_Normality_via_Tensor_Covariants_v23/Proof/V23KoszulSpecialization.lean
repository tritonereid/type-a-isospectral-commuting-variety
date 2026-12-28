import Proof.V23KoszulRelative
import Proof.V23KoszulResolution
import Proof.V23KoszulFixedChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Specialization of the invariant complex

The fixed Koszul terms and their cokernel commute with arbitrary base
change. If the original cokernel is flat over the parameter ring, the
new Koszul complex remains exact in all positive degrees, including at
a closed fiber.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

variable {D S M N G ι : Type} [CommRing D] [CommRing S] [Algebra D S]
  [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N] [Module S N]
  [IsScalarTower D S N] [Group G] [MulAction G ι] [Fintype ι] [DecidableEq ι]
  (f : M →ₗ[D] N) (σ : Representation D G M) (τ : Representation S G N)
  (h : ∀ (g : G) (m : M), f (σ g m) = τ g (f m))
  (δ : ι → Module.End D M) (ε : ι → Module.End S N)
  (hd : ∀ i m, f (δ i m) = ε i (f m))
  (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))
  (hε : ∀ (g : G) (i : ι) (n : N), τ g (ε i n) = ε (g • i) (τ g n))

def extendHzero : Hzero σ δ hδ →ₗ[D] Hzero τ ε hε :=
  (LinearMap.range (fixedDiff σ δ hδ 0)).liftQ
    (((LinearMap.range (fixedDiff τ ε hε 0)).mkQ.restrictScalars D).comp
      (extendFixed f σ τ h ι 0)) (by
        rintro _ ⟨z,rfl⟩
        rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
          extendFixed_diff f σ τ h δ ε hd hδ hε,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _)

variable [Fintype G] [Invertible (Fintype.card G : D)] [Invertible (Fintype.card G : S)]

lemma extendHzero_base (hf : IsBaseChange S f) :
    IsBaseChange S (extendHzero f σ τ h δ ε hd hδ hε) :=
  IsBaseChange.of_right_exact S (extendFixed f σ τ h ι 1) (extendFixed f σ τ h ι 0)
    (extendHzero f σ τ h δ ε hd hδ hε)
    (f := fixedDiff σ δ hδ 0) (g := (LinearMap.range (fixedDiff σ δ hδ 0)).mkQ)
    (f' := fixedDiff τ ε hε 0) (g' := (LinearMap.range (fixedDiff τ ε hε 0)).mkQ)
    (LinearMap.ext (extendFixed_diff f σ τ h δ ε hd hδ hε 0)) rfl
    (extendFixed_base f σ τ h hf 1) (extendFixed_base f σ τ h hf 0)
    (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)

lemma extendHzero_generator (m : M) :
    extendHzero f σ τ h δ ε hd hδ hε (generator σ δ hδ m) =
      generator τ ε hε (f m) := by
  have e : extendForm S f 0 (constants D ι M m) = constants S ι N (f m) := by
    apply ext_form (D := D) S
    intro v
    exact extendForm_apply S f 0 (constants D ι M m) v
  change (LinearMap.range (fixedDiff τ ε hε 0)).mkQ
      (extendFixed f σ τ h ι 0 (project _ (constants D ι M m))) =
    (LinearMap.range (fixedDiff τ ε hε 0)).mkQ (project _ (constants S ι N (f m)))
  rw [extendFixed,onFixed_project,e]

variable {R A P : Type} [CommRing R] [Algebra R D] [Algebra R S] [IsScalarTower R D S]
  [AddCommGroup A] [Module R A] {u : A →ₗ[R] S}
  [Module R M] [IsScalarTower R D M] [Module.Flat R D] [Module.Projective D M]
  [AddCommGroup P] [Module R P] [Module D P] [IsScalarTower R D P] [Module.Flat R P]

include h hd in
theorem specialize_exact (hf : IsBaseChange S f) (hu : IsBaseChange D u)
    (e : Hzero σ δ hδ ≃ₗ[D] P)
    (he : ∀ i, Function.Exact (fixedDiff σ δ hδ (i+1)) (fixedDiff σ δ hδ i)) (q : ℕ) :
    Function.Exact (fixedDiff τ ε hε (q+1)) (fixedDiff τ ε hε q) := by
  refine relative_exact hu (fixedForm σ ι) (fixedForm τ ι)
    (fixedDiff σ δ hδ) (fixedDiff τ ε hε) (extendFixed f σ τ h ι)
    (extendFixed_base f σ τ h hf) (extendFixed_diff f σ τ h δ ε hd hδ hε)
    (augment σ δ hδ e) ?_ he (augment_exact σ δ hδ e) (augment_surj σ δ hδ e) q
  intro i
  have := fixed_projective σ (ι := ι) i
  exact Module.Flat.trans R D _

end IsoComm.V23.Koszul
