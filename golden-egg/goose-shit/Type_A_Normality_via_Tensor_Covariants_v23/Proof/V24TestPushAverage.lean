import Proof.V24RingedUpper
import Proof.V24FixedRealize

/-!
# From fixed-part vanishing to the zero averaging operator

A split Reynolds operator provides maps into and out of the universal
fixed object. If the equalizer of the group operators is zero, its
averaging projector is zero and every coinvariant quotient map is
zero. We apply this directly to the restriction of the derived complex
of covariants in the degree preceding the rank.
-/

noncomputable section
namespace IsoComm.V23.TestPush
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000

section
variable {C : Type 1} [Category.{0} C] [Abelian C] [HasProducts.{0} C]
    {G : Type} [Group G] [Fintype G] {A B I : C} {ρ : G → (A ⟶ A)}
    (d : Fixed.Reynolds ρ I) (h : IsZero (Ringed.fixed ρ))

include h

lemma inclusion_zero : d.incl = 0 := by
  have he := (Ringed.invariant_iff ρ d.incl).mpr d.fixed
  have hz := h.eq_of_tgt (equalizer.lift d.incl he) 0
  exact (equalizer.lift_ι d.incl he).symm.trans (by rw [hz,zero_comp])

include d

theorem fixed_zero : IsZero I := by
  rw [IsZero.iff_id_eq_zero, ← d.split, inclusion_zero d h, zero_comp]

theorem coinvariant_zero (u : A ⟶ B) (hu : ∀ g, ρ g ≫ u = u) : u = 0 := by
  rw [← d.proj_desc u hu, inclusion_zero d h, zero_comp, comp_zero]
end

open AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Compare V19.Hilb.External V19.Cx Sheaves
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev sourceIn (a : ℤ) := (Ringed.along s a).obj (covariants n m)
abbrev restrictedS (a : ℤ) (σ : Orderings m) : sourceIn s a ⟶ sourceIn s a :=
  (Ringed.along s a).map (operator (permute n σ).map)

abbrev source (s : Stratum n m α) := sourceIn s ((s.rank:ℤ)-1)

abbrev invariants (a : ℤ) := (Ringed.along s a).obj (object (fixedCube n m).complex)

def reynolds (a : ℤ) : Fixed.Reynolds (restrictedS s a) (invariants s a) :=
  (covariantFixed n m).map (Ringed.along s a)

theorem invariants_zero (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank:ℤ)-1 ≤ a) :
    IsZero (invariants s a) :=
  fixed_zero (reynolds s a) (Ringed.covariants_fixed_upper s hr a ha)

theorem average_zero (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank:ℤ)-1 ≤ a) :
    (reynolds s a).proj ≫ (reynolds s a).incl = 0 := by
  rw [(invariants_zero s hr a ha).eq_of_tgt (reynolds s a).proj 0,zero_comp]

theorem invariant_quotient (hr : 2 ≤ s.rank)
    {B : Ringed.Modules (Parts.inclusion s)} (f : source s ⟶ B)
    (h : ∀ σ, restrictedS s ((s.rank:ℤ)-1) σ ≫ f = f) : f = 0 :=
  coinvariant_zero (reynolds s _) (Ringed.covariants_fixed_upper s hr _ le_rfl) f h

end IsoComm.V23.TestPush
