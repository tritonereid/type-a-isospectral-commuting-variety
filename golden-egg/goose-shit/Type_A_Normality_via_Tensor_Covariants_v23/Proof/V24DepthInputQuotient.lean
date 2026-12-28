import Proof.V24DepthInputDepth
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# A dimension upper bound for the depth of a quotient

The height of a proper ideal plus the dimension of its quotient is at
most the ambient dimension. The depth of the quotient as an ambient
module is bounded by its dimension as a ring. The second assertion
uses regular sequences carried through the quotient homomorphism.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open RingTheory.Sequence IsLocalRing
variable {R : Type} [CommRing R] (I : Ideal R)

theorem height_dimension (hi : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ I) ≤ ringKrullDim R := by
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hi
  have : Nontrivial R := (Ideal.Quotient.mk I).domain_nontrivial
  rw [ringKrullDim,ringKrullDim,Order.krullDim_eq_iSup_coheight_of_nonempty,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,
    ← WithBot.coe_add,WithBot.coe_le_coe, ENat.add_iSup]
  refine iSup_le fun p => ?_
  let q := PrimeSpectrum.comap (Ideal.Quotient.mk I) p
  refine le_iSup_of_le q (add_le_add ?_ ?_)
  · rw [← PrimeSpectrum.height_eq_orderHeight]
    exact Ideal.height_mono (show I ≤ q.asIdeal from fun x hx => by
      change Ideal.Quotient.mk I x ∈ p.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact p.asIdeal.zero_mem)
  · exact Order.coheight_le_coheight_apply_of_strictMono _
      (RingHom.strictMono_comap_of_surjective (f:=Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective) p

lemma regular_quotient {L : List R} (h : IsRegular (R ⧸ I) L) :
    IsRegular (R ⧸ I) (L.map (Ideal.Quotient.mk I)) :=
  ((AddEquiv.refl (R ⧸ I)).isRegular_congr (bs:=L.map (Ideal.Quotient.mk I)) <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun _ _ _ => rfl).mp h

theorem depth_quotient_le [IsNoetherianRing R] [IsLocalRing R] (hi : I ≠ ⊤) :
    (IsLocalRing.depth (ModuleCat.of R (R ⧸ I)) : WithBot ℕ∞) ≤
      ringKrullDim (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hi
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hne : ringKrullDim (R ⧸ I) ≠ ⊥ :=
    (show (⊥ : WithBot ℕ∞) < ringKrullDim (R ⧸ I) from
      lt_of_lt_of_le (by simp) ringKrullDim_nonneg_of_nontrivial).ne'
  rw [IsLocalRing.depth_eq_sSup_length_isRegular,
    ← WithBot.coe_unbot (ringKrullDim (R ⧸ I)) hne, WithBot.coe_le_coe]
  apply sSup_le
  rintro _ ⟨L,hr,_,rfl⟩
  let K := L.map (Ideal.Quotient.mk I)
  have hk : IsRegular (R ⧸ I) K := regular_quotient I hr
  have hK : Ideal.ofList K ≠ ⊤ := by
    intro he
    apply hk.top_ne_smul
    change (⊤ : Ideal (R ⧸ I)) = Ideal.ofList K • (⊤ : Ideal (R ⧸ I))
    rw [he]
    simp
  have : Nontrivial ((R ⧸ I) ⧸ Ideal.ofList K) := Submodule.Quotient.nontrivial_iff.mpr hK
  apply WithBot.coe_le_coe.mp
  have hl : K.length = L.length := List.length_map _
  rw [WithBot.coe_unbot, WithBot.coe_natCast, ← hl,
    ← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular K hk]
  exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial


end IsoComm.V23.DepthInput
