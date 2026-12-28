import Proof.V23PairTranscendence
import Proof.V19DepthDimAffine

/-!
# Bounding a component in a product over a common base

Neither fiber need be a domain. The two images in a common field are
affine domains, and their dimensions are bounded by those of the fibers.
-/
noncomputable section
namespace IsoComm.V23.Pair
open Algebra V19.Hilb
open scoped Classical
set_option synthInstance.maxHeartbeats 75000
set_option maxHeartbeats 550000

lemma trdeg_range {K L U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing U] [Algebra K U] [FiniteType K U] {d : ℕ}
    (f : U →ₐ[K] L) (hd : ringKrullDim U ≤ (d : WithBot ℕ∞)) :
    trdeg K f.range ≤ d := by
  have : FiniteType K f.range :=
    FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨b,hb,he⟩ := Dimension.affine K f.range
  have h := (ringKrullDim_le_of_surjective f.rangeRestrict.toRingHom
    f.rangeRestrict_surjective).trans hd
  rw [hb,← WithBot.coe_natCast,← WithBot.coe_natCast,WithBot.coe_le_coe,Nat.cast_le] at h
  rw [he,Nat.cast_le]
  exact h

theorem dimension_bound (k A K : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [FiniteType k A] [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K]
    {D L U V : Type} [CommRing D] [IsDomain D] [Algebra k D] [FiniteType k D]
    [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [CommRing U] [Algebra K U] [FiniteType K U]
    [CommRing V] [Algebra K V] [FiniteType K V]
    (h : D →ₐ[k] L) (hi : Function.Injective h) (f : U →ₐ[K] L) (g : V →ₐ[K] L)
    (hh : ∀ x : D, h x ∈ f.range ⊔ g.range) (d : ℕ)
    (hf : ringKrullDim U ≤ (d : WithBot ℕ∞)) (hg : ringKrullDim V ≤ (d : WithBot ℕ∞)) :
    ringKrullDim D ≤ ringKrullDim A + ↑(2 * d) := by
  let W := f.range ⊔ g.range
  let i : D →ₐ[k] W := h.codRestrict (W.restrictScalars k) hh
  have hi' : Function.Injective i := fun _ _ e => hi (congrArg Subtype.val e)
  obtain ⟨a,ha,ha'⟩ := Dimension.affine_fraction k A K
  obtain ⟨b,hb,hb'⟩ := Dimension.affine k D
  have hinj := trdeg_le_of_injective i hi'
  rw [hb',← trdeg_add_eq k K (A := ↥W),ha'] at hinj
  have hl := hinj.trans (add_le_add le_rfl
    ((trdeg_sup f.range g.range).trans (add_le_add (trdeg_range f hf) (trdeg_range g hg))))
  rw [← Nat.cast_add,← Nat.cast_add,Nat.cast_le,← two_mul] at hl
  rw [ha,hb,← Nat.cast_add,← WithBot.coe_natCast,← WithBot.coe_natCast,WithBot.coe_le_coe,
    Nat.cast_le]
  exact hl

end IsoComm.V23.Pair
