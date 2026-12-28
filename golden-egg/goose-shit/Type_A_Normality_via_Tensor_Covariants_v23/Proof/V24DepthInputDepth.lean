import Proof.V24DepthInputDimension
import Proof.Acyclic
import Proof.V19DepthTensor
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Depth inequalities for resolutions

The depth lemma and the preservation of weak regular sequences by flat
modules give the projective dimension estimate for arbitrary targets.
No finiteness assumption on the syzygies is needed. We state both the
bound for a specified regular sequence and the local depth version.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open RingTheory.Sequence IsLocalRing

lemma flat_depth (I : Ideal R) (L : List R) (hl : ∀ x ∈ L, x ∈ I)
    (hr : IsWeaklyRegular R L) (M : ModuleCat.{0} R) [Module.Flat R M] :
    (L.length : ℕ∞) ≤ I.depth M :=
  Acyclic.depth_of_regular I M L hl (V19.Depth.flat_transfer hr)

lemma depth_short (I : Ideal R) (T : ShortComplex (ModuleCat.{0} R)) (h : T.ShortExact) :
    I.depth T.X₂ ⊓ (I.depth T.X₁ - 1) ≤ I.depth T.X₃ :=
  ModuleCat.depth_min_snd_fst_sub_one_le_trd_right _ T h

theorem depth_from_regular (I : Ideal R) (L : List R) (hl : ∀ x ∈ L, x ∈ I)
    (hr : IsWeaklyRegular R L) (M : ModuleCat.{0} R) (h : HasProjectiveDimensionLE M d) :
    (L.length : ℕ∞) - d ≤ I.depth M := by
  induction d generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h
    rw [Nat.cast_zero, tsub_zero]
    exact flat_depth I L hl hr M
  | succ d ih =>
    let T := M.projectiveShortComplex
    have hs : T.ShortExact := M.shortExact_projectiveShortComplex
    have hm := (hs.hasProjectiveDimensionLT_X₃_iff d
      (inferInstanceAs (Projective T.X₂))).mp h
    refine le_trans (le_inf (tsub_le_self.trans (flat_depth I L hl hr T.X₂)) ?_)
      (depth_short I T hs)
    rw [Nat.cast_succ, ← tsub_tsub]
    exact tsub_le_tsub_right (ih T.X₁ hm) _

section Local
variable [IsNoetherianRing R] [IsLocalRing R]

theorem depth_from_projective (I : Ideal R) (hi : I ≠ ⊤)
    (M : ModuleCat.{0} R) (h : HasProjectiveDimensionLE M d) :
    I.depth (ModuleCat.of R R) ≤ I.depth M + d := by
  rw [IsLocalRing.ideal_depth_eq_sSup_length_isRegular I hi]
  apply sSup_le
  rintro _ ⟨L,hr,hl,rfl⟩
  exact tsub_le_iff_right.mp (depth_from_regular I L hl hr.toIsWeaklyRegular M h)

theorem local_depth_from_projective (M : ModuleCat.{0} R) (h : HasProjectiveDimensionLE M d) :
    IsLocalRing.depth (ModuleCat.of R R) ≤ IsLocalRing.depth M + d :=
  depth_from_projective (maximalIdeal R) Ideal.IsPrime.ne_top' M h

theorem depth_le_dimension :
    (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ ringKrullDim R := by
  have hne : ringKrullDim R ≠ ⊥ :=
    (show (⊥ : WithBot ℕ∞) < ringKrullDim R from
      lt_of_lt_of_le (by simp) ringKrullDim_nonneg_of_nontrivial).ne'
  rw [IsLocalRing.depth_eq_sSup_length_isRegular,
    ← WithBot.coe_unbot (ringKrullDim R) hne, WithBot.coe_le_coe]
  apply sSup_le
  rintro _ ⟨L,hr,_,rfl⟩
  have hI : Ideal.ofList L ≠ ⊤ := by
    intro he
    apply hr.top_ne_smul
    change (⊤ : Ideal R) = Ideal.ofList L • (⊤ : Ideal R)
    rw [he]
    simp
  have : Nontrivial (R ⧸ Ideal.ofList L) := Submodule.Quotient.nontrivial_iff.mpr hI
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_unbot, WithBot.coe_natCast, ← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular L hr]
  exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial

end Local

/-- The Cohen–Macaulay equality at every prime, expressed using actual
localizations, Ext depth, and Krull heights. -/
def CohenMacaulay (R : Type) [CommRing R] : Prop :=
  ∀ P : Ideal R, ∀ [P.IsPrime],
    IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P)) = P.height

lemma CohenMacaulay.dimension (h : CohenMacaulay R) (P : Ideal R) [P.IsPrime] :
    (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P)
      (Localization.AtPrime P)) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime P) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P, h P]

theorem CohenMacaulay.projective_bound [IsNoetherianRing R] (h : CohenMacaulay R)
    (P : Ideal R) [P.IsPrime] (M : ModuleCat.{0} (Localization.AtPrime P))
    (hp : HasProjectiveDimensionLE M d) :
    P.height ≤ IsLocalRing.depth M + d := by
  rw [← h P]
  exact local_depth_from_projective M hp

end IsoComm.V23.DepthInput
