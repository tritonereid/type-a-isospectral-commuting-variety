import Proof.V24HartogsAffine
import Proof.V24HartogsCharts
import Proof.V24HartogsGlue

/-!
# Hartogs extension on a locally Noetherian normal scheme

An open containing all points of codimension zero and one does not change
regular functions, even after intersecting with any open subset. This holds
for non-affine and disconnected schemes and requires no separatedness.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {X Y : Scheme.{u}}
lemma restriction_congr {V V' W W' : X.Opens} (hV : V = V') (hW : W = W')
    (h : V ≤ W) (h' : V' ≤ W') :
    IsIso (X.presheaf.map (homOfLE h).op) ↔ IsIso (X.presheaf.map (homOfLE h').op) := by
  subst V W
  rfl

/-- Transport an extension result through an open immersion. -/
lemma on_image (j : X ⟶ Y) [IsOpenImmersion j] (U : Y.Opens)
    (h : IsIso (X.presheaf.map
      (homOfLE (show j ⁻¹ᵁ U ≤ ⊤ from le_top)).op)) :
    IsIso (Y.presheaf.map
      (homOfLE (show j.opensRange ⊓ U ≤ j.opensRange from inf_le_left)).op) := by
  have h₁ := j.isIso_app j.opensRange le_rfl
  have h₂ := j.isIso_app (j.opensRange ⊓ U) inf_le_left
  rw [← isIso_comp_right_iff _ (j.app (j.opensRange ⊓ U)), j.naturality,
    isIso_comp_left_iff]
  have hle : j ⁻¹ᵁ (j.opensRange ⊓ U) ≤ j ⁻¹ᵁ j.opensRange := by
    rw [j.preimage_opensRange]
    exact le_top
  change IsIso (X.presheaf.map (homOfLE hle).op)
  have e : j ⁻¹ᵁ (j.opensRange ⊓ U) = j ⁻¹ᵁ U := by
    rw [j.preimage_inf, j.preimage_opensRange, top_inf_eq]
  exact (restriction_congr e j.preimage_opensRange hle le_top).mpr h

/-- An open meeting every prime of height less than two on a normal affine
domain chart has the extension property on that chart. -/
lemma on_chart {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (j : Spec R ⟶ X) [IsOpenImmersion j]
    (U : X.Opens) (hU : ∀ x : X, Order.coheight x < 2 → x ∈ U) :
    Function.Bijective (res (show j.opensRange ⊓ U ≤ j.opensRange from inf_le_left)) := by
  apply (ConcreteCategory.isIso_iff_bijective
    (X.presheaf.map (homOfLE (show j.opensRange ⊓ U ≤ j.opensRange from inf_le_left)).op)).mp
  apply on_image
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hc : ∀ p : Spec R, p.asIdeal.height < 2 → p ∈ j ⁻¹ᵁ U := by
    intro p hp
    apply hU (j p)
    rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
    exact hp
  exact affine (A := R) (j ⁻¹ᵁ U) hc

variable [IsLocallyNoetherian X]

lemma Normal.localExtension (h : Normal X) (U : X.Opens)
    (hU : ∀ x : X, Order.coheight x < 2 → x ∈ U) : LocalExtension U := by
  intro W x
  obtain ⟨R, j, hj, hn, hd, hc, hx, hw⟩ := h.chart x.property
  exact ⟨j.opensRange, hw, hx, on_chart j U hU⟩

/-- Extension and uniqueness after intersecting with any open subset. -/
theorem Normal.restriction (h : Normal X) (U : X.Opens)
    (hU : ∀ x : X, Order.coheight x < 2 → x ∈ U) (W : X.Opens) :
    Function.Bijective (X.presheaf.map
      (homOfLE (show W ⊓ U ≤ W from inf_le_left)).op) :=
  (h.localExtension U hU).bijective W

/-- Hartogs extension on all of a locally Noetherian normal scheme. -/
theorem Normal.global (h : Normal X) (U : X.Opens)
    (hU : ∀ x : X, Order.coheight x < 2 → x ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mp
  apply (restriction_congr (X := X) (top_inf_eq U).symm rfl le_top inf_le_left).mpr
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (h.restriction U hU ⊤)

/-- Equivalent statement with codimension bounded below on the complement. -/
theorem Normal.of_complement (h : Normal X) (U : X.Opens)
    (hU : ∀ x : X, x ∉ U → 2 ≤ Order.coheight x) :
    Function.Bijective (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) :=
  h.global U fun x hx => by_contra fun hx' => (hU x hx').not_gt hx

/-- On every open, the pullback of functions along an open immersion whose
image contains every point of codimension at most one is an isomorphism. -/
theorem Normal.app (h : Normal X) (j : Y ⟶ X) [IsOpenImmersion j]
    (hj : ∀ x : X, Order.coheight x < 2 → x ∈ j.opensRange) (W : X.Opens) :
    IsIso (j.app W) := by
  have he : IsIso (X.presheaf.map
      (homOfLE (show j.opensRange ⊓ W ≤ W from inf_le_right)).op) := by
    apply (restriction_congr (inf_comm j.opensRange W) (Eq.refl W)
      inf_le_right inf_le_left).mpr
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (h.restriction j.opensRange hj W)
  rw [← IsOpenImmersion.map_ΓIso_inv j W]
  infer_instance

/-- The canonical map from the structure sheaf to the direct image of
the structure sheaf of the open is an isomorphism of ring presheaves. -/
theorem Normal.directImage (h : Normal X) (j : Y ⟶ X) [IsOpenImmersion j]
    (hj : ∀ x : X, Order.coheight x < 2 → x ∈ j.opensRange) :
    IsIso j.c := by
  have hi : ∀ W, IsIso (j.c.app W) := fun W => h.app j hj W.unop
  exact NatIso.isIso_of_isIso_app _

end IsoComm.V23.Hartogs
