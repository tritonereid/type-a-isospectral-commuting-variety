import Proof.V19DepthOpenDiagram

/-! # Localization and principal-open transitions from a field of fractions -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

variable {F : Type} [Field F]
    {d : ℕ} (C : Finset (Fin d) → Subring F) (hC : Monotone C) (r : Fin d → Fin d → F)
    (hr : ∀ (S : Finset (Fin d)) {i}, i ∈ S → ∀ j, r i j ∈ C S)

def weight (S : Finset (Fin d)) (i : ↥S) (j : Fin d) : C S :=
  if j ∈ S then 1 else ⟨r i.val j,hr S i.property j⟩

lemma weight_val (S : Finset (Fin d)) (i : ↥S) (T : Finset (Fin d)) :
    (∏ j ∈ T, weight C r hr S i j : C S).val =
      ∏ j ∈ T, if j ∈ S then 1 else r i.val j := by
  change (C S).subtype (∏ j ∈ T, weight C r hr S i j) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => by unfold weight; split <;> rfl

variable (hu : ∀ i j, r i j * r j i = 1)
    (hc : ∀ {S T : Finset (Fin d)} {i : Fin d}, i ∈ S → ∀ {x}, x ∈ C T →
      ∃ a : ℕ, (∏ j ∈ T, if j ∈ S then 1 else r i j) ^ a * x ∈ C S)
include hu hc

theorem localized {S T : Finset (Fin d)} (h : S ⊆ T) (i : ↥S) :
    letI := (Subring.inclusion (hC h)).toAlgebra
    IsLocalization.Away (∏ j ∈ T, weight C r hr S i j) (C T) := by
  let := (Subring.inclusion (hC h)).toAlgebra
  apply IsLocalization.Away.mk
  · rw [map_prod,IsUnit.prod_iff]
    intro j hj
    unfold weight
    split
    · exact isUnit_one.map _
    · apply isUnit_iff_exists_inv.mpr
      exact ⟨⟨r j i.val,hr T hj _⟩,Subtype.ext (hu i.val j)⟩
  · intro x
    obtain ⟨a,ha⟩ := hc i.property x.property
    refine ⟨a,⟨_,ha⟩,?_⟩
    apply Subtype.ext
    change x.val * ((∏ j ∈ T, weight C r hr S i j : C S).val ^ a) = _
    rw [weight_val,mul_comm]
    rfl
  · intro x y hxy
    have he : x = y := Subtype.ext (congrArg (fun z : C T => z.val) hxy)
    exact ⟨0,by rw [he]⟩

def ofSubrings : Atlas d where
  B S := CommRingCat.of (C S)
  step h := Subring.inclusion (hC h)
  refl _ := rfl
  trans _ _ := rfl
  weight := weight C r hr
  loc h i := localized C hC r hr hu hc h i

end IsoComm.V19.Hilb.Glued
