import Proof.V24DepthInputQuotient
import Proof.V24DepthInputLocal

/-!
# Auslander–Buchsbaum equalities for the ideal and quotient

The perfect codimension-two case admits a direct proof. Apply the
depth lemma to the presentation of the quotient and use its dimension
upper bound to obtain both reverse inequalities. Together with the
projective dimensions this gives both Auslander–Buchsbaum equalities,
without any regularity assumption beyond Cohen–Macaulayness.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open IsLocalRing
variable {R : Type} [CommRing R] [IsNoetherianRing R] {I : Ideal R}

lemma exact_depths {D d q : ℕ∞} (hf : D ≠ ⊤)
    (h : D ⊓ (d-1) ≤ q) (hq : q + 2 ≤ D) (hd : D ≤ d+1) :
    d+1 = D ∧ q+2 = D := by
  have hlt : q < D := by
    have hn : q ≠ ⊤ := ne_top_of_le_ne_top hf ((le_self_add).trans hq)
    exact (ENat.add_one_le_iff hn).mp
      (le_trans (add_le_add_right (by decide : (1 : ℕ∞) ≤ 2) _) hq)
  have hb : d - 1 ≤ q := (inf_le_iff.mp h).resolve_left hlt.not_ge
  have he : d+1 ≤ q+2 := by
    rw [show (2 : ℕ∞) = 1+1 by rfl, ← add_assoc]
    exact add_le_add_left (tsub_le_iff_right.mp hb) _
  exact ⟨le_antisymm (he.trans hq) hd,le_antisymm hq (hd.trans he)⟩

section
variable [IsLocalRing R]

theorem PlaneIdeal.depth_eq (h : PlaneIdeal I) (hi : I ≠ ⊤)
    (hc : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) = ringKrullDim R) :
    IsLocalRing.depth (ModuleCat.of R I) + 1 = IsLocalRing.depth (ModuleCat.of R R) ∧
    IsLocalRing.depth (ModuleCat.of R (R ⧸ I)) + 2 = IsLocalRing.depth (ModuleCat.of R R) := by
  have he := height_dimension I hi
  rw [h.height hi, ← hc] at he
  have hf : IsLocalRing.depth (ModuleCat.of R R) ≠ ⊤ := by
    have hm : IsLocalRing.depth (ModuleCat.of R R) = (maximalIdeal R).height :=
      WithBot.coe_eq_coe.mp (hc.trans maximalIdeal_height_eq_ringKrullDim.symm)
    rw [hm]
    exact Ideal.height_ne_top_of_isPrime
  refine exact_depths hf (depth_short (maximalIdeal R) (inclusion I) (inclusion_exact I))
    ?_ (by simpa using local_depth_from_projective (ModuleCat.of R I) h.bound)
  apply WithBot.coe_le_coe.mp
  rw [add_comm, WithBot.coe_add]
  exact (add_le_add_right (depth_quotient_le I hi) _).trans he

theorem PlaneIdeal.quotient_dimension (h : PlaneIdeal I) (hi : I ≠ ⊤) :
    projectiveDimension (ModuleCat.of R (R ⧸ I)) = 2 := by
  have hiff := fun d => (inclusion_exact I).hasProjectiveDimensionLT_X₃_iff d
    (inferInstanceAs (Projective (ModuleCat.of R R)))
  rw [show (2 : WithBot ℕ∞) = ↑(2:ℕ) by norm_num]
  refine le_antisymm ((projectiveDimension_le_iff _ 2).mpr ((hiff 1).mpr h.bound))
    ((projectiveDimension_ge_iff _ 2).mpr ?_)
  intro hp
  have hpr : Projective (ModuleCat.of R I) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr ((hiff 0).mp hp)
  rw [← IsProjective.iff_projective] at hpr
  exact h.not_projective hi hpr
end

theorem PlaneIdeal.auslander_buchsbaum (h : PlaneIdeal I) (hc : CohenMacaulay R)
    (P : Ideal R) [P.IsPrime] (hi : I ≤ P) :
    let B := Localization.AtPrime P
    let J := atPoint P I
    projectiveDimension (ModuleCat.of B J) = 1 ∧
      IsLocalRing.depth (ModuleCat.of B J) + 1 = P.height ∧
      projectiveDimension (ModuleCat.of B (B ⧸ J)) = 2 ∧
      IsLocalRing.depth (ModuleCat.of B (B ⧸ J)) + 2 = P.height := by
  have hp := h.pull (S:=Localization.AtPrime P)
  have hne := proper_at P hi
  obtain ⟨hd,hq⟩ := hp.depth_eq hne (hc.dimension P)
  exact ⟨hp.dimension hne,hd.trans (hc P),hp.quotient_dimension hne,hq.trans (hc P)⟩


end IsoComm.V23.DepthInput
