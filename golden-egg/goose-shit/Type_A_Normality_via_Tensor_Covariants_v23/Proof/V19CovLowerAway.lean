import Proof.V19DepthDimAffine
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Dimension comparison along a principal overlap

A dominant affine family in a special fiber remains of its original
dimension after restriction to any nonempty principal open.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Lower
open Algebra
open scoped nonZeroDivisors TensorProduct

lemma away_dim (k : Type) [Field k] {Z : Type} [CommRing Z] [IsDomain Z]
    [Algebra k Z] [Algebra.FiniteType k Z] {z : Z} (hz : z ≠ 0) :
    ringKrullDim (Localization.Away z) = ringKrullDim Z := by
  let T := Localization.Away z
  have h : Submonoid.powers z ≤ Z⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hz)
  have : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T h
  have : FaithfulSMul Z T := (faithfulSMul_iff_algebraMap_injective Z T).mpr
    (IsLocalization.injective T h)
  have : Algebra.FiniteType k T := Algebra.FiniteType.trans (S := Z) inferInstance inferInstance
  obtain ⟨d,hd,hd'⟩ := Dimension.affine k Z
  obtain ⟨e,he,he'⟩ := Dimension.affine k T
  have hh : trdeg k T = trdeg k Z := by
    rw [← trdeg_add_eq k Z,trdeg_eq_zero_iff.mpr
      (IsLocalization.isAlgebraic T (Submonoid.powers z)),add_zero]
  have heq : e = d := Nat.cast_injective (R := Cardinal) (he'.symm.trans (hh.trans hd'))
  exact he.trans (heq ▸ hd.symm)

lemma dim_map {A Z : Type} [CommRing A] [CommRing Z] [IsDomain Z] {k : Type}
    [Field k] [Algebra k A] [Algebra k Z] [Algebra.FiniteType k Z]
    {f : A →ₐ[k] Z} (hf : Function.Surjective f) {a : A} (ha : f a ≠ 0) :
    ringKrullDim Z ≤ ringKrullDim (Localization.Away a) := by
  rw [← away_dim k ha]
  let g := IsLocalization.Away.mapₐ (Localization.Away a) (Localization.Away (f a)) f a
  exact ringKrullDim_le_of_surjective g.toRingHom
    (IsLocalization.Away.mapₐ_surjective_of_surjective a hf)

lemma dim_le {A : Type} [CommRing A] (a : A) :
    ringKrullDim (Localization.Away a) ≤ ringKrullDim A := by
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap A (Localization.Away a)))
  intro x y h
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
    ((IsLocalization.orderEmbedding (Submonoid.powers a) (Localization.Away a)).strictMono
      ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h))

variable {R k A B : Type} [CommRing R] [Field k] [Algebra R k]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B]

lemma overlap_le (k : Type) [Field k] [Algebra R k] (a : A) [IsLocalization.Away a B] :
    ringKrullDim (k ⊗[R] B) ≤ ringKrullDim (k ⊗[R] A) := by
  rw [ringKrullDim_eq_of_ringEquiv
    (IsLocalization.Away.tensorProductEquivTMulRight R k a B).toRingEquiv]
  exact dim_le _

lemma dim_overlap {Z : Type} [CommRing Z] [IsDomain Z] [Algebra k Z] [Algebra.FiniteType k Z]
    {f : k ⊗[R] A →ₐ[k] Z} (hf : Function.Surjective f)
    (a : A) [IsLocalization.Away a B] (ha : f (1 ⊗ₜ[R] a) ≠ 0) :
    ringKrullDim Z ≤ ringKrullDim (k ⊗[R] B) := by
  rw [ringKrullDim_eq_of_ringEquiv
    (IsLocalization.Away.tensorProductEquivTMulRight R k a B).toRingEquiv]
  exact dim_map hf ha

end IsoComm.V19.Hilb.Lower
