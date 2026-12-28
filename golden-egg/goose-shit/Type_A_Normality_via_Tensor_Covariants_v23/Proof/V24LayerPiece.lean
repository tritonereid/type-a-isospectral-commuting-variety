import Proof.V24LayerReduced

/-! # Every diagonal stratum is a reduced open and closed piece of the layer -/

noncomputable section
namespace IsoComm.V23.Layers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open V19 V19.Cx V19.Stratum Parts
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 82000
variable {n m r : ℕ}

open Scheme.IdealSheafData

lemma radical_kernel {A B : Scheme.{0}} (i : A ⟶ B) [QuasiCompact i] [AlgebraicGeometry.IsReduced A] :
    vanishingIdeal i.ker.support = i.ker := by
  rw [vanishingIdeal_support]
  ext V : 2
  rw [radical_ideal,Scheme.Hom.ker_apply,RingHom.ker_eq_comap_bot,← Ideal.comap_radical,
    Ideal.radical_eq_iff.mpr Ideal.isRadical_bot]

lemma kernel_eq {A B T : Scheme.{0}} (i : A ⟶ T) (j : B ⟶ T)
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j) :
    i.ker = j.ker := by
  have he : i.ker.support = j.ker.support := by
    apply SetLike.coe_injective
    rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker,h]
  exact (radical_kernel i).symm.trans ((congrArg vanishingIdeal he).trans (radical_kernel j))

variable {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev piece : (closed n m s.rank).Opens := inc n m s.rank ⁻¹ᵁ around s
abbrev attach : (piece s).toScheme ⟶ stage n m s.rank := (piece s).ι ≫ inc n m s.rank

lemma on_piece (hr : 0 < s.rank) (x : closed n m s.rank) :
    x ∈ piece s ↔ prime (inc n m s.rank x) ∈ s.locus := by
  let p := prime (inc n m s.rank x)
  have eq : (PrimeStratum p.asIdeal).rank = s.rank := (at_closed hr _).mp ⟨x,rfl⟩
  change (PrimeStratum p.asIdeal).diagonal ≤ s.diagonal ↔
    (PrimeStratum p.asIdeal).diagonal = s.diagonal
  refine ⟨fun h => h.eq_or_lt.resolve_right (fun h' => ?_),Eq.le⟩
  exact (PrimeStratum p.asIdeal).rank_strict h' |>.ne eq

lemma range_piece (hr : 0 < s.rank) :
    Set.range (attach s) = Set.range (inclusion s) := by
  apply (Set.image_injective.mpr (U n m s.rank).ι.isOpenEmbedding.injective)
  rw [← Set.range_comp,← Set.range_comp]
  change Set.range _ = Set.range (fun z : (openPart s).toScheme =>
    (U n m s.rank).ι (inclusion s z))
  rw [range_stratum]
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (on_piece s hr z.val).mp z.property
  · intro hp
    obtain ⟨z,hz⟩ := (show p ∈ Set.range (fun z : (openPart s).toScheme =>
      (U n m s.rank).ι (inclusion s z)) from (range_stratum s).symm ▸ hp)
    have hrank : (PrimeStratum p.asIdeal).rank = s.rank := by
      have e : (PrimeStratum p.asIdeal).diagonal = s.diagonal := hp
      exact le_antisymm ((PrimeStratum p.asIdeal).rank_mono e.le) (s.rank_mono e.ge)
    have hz' : prime (inclusion s z) = p := hz
    obtain ⟨x,hx⟩ := (at_closed hr (inclusion s z)).mpr (by rw [hz',hrank])
    exact ⟨⟨x,(on_piece s hr x).mpr (by rw [hx,hz']; exact hp)⟩,
      (congrArg prime hx).trans hz'⟩


lemma piece_closed (hr : 0 < s.rank) : IsClosedImmersion (attach s) :=
  .of_isPreimmersion _ ((range_piece s hr).symm ▸ (inclusion s).isClosedEmbedding.isClosed_range)

theorem piece_iso (hr : 0 < s.rank) :
    ∃ e : (openPart s).toScheme ≅ (piece s).toScheme, e.hom ≫ attach s = inclusion s := by
  have := piece_closed s hr
  have := isReduced_of_isOpenImmersion (piece s).ι
  have := isReduced_of_isOpenImmersion (openPart s).ι
  have he := kernel_eq (attach s) (inclusion s) (range_piece s hr)
  have := IsClosedImmersion.isIso_lift _ _ he
  exact ⟨asIso (IsClosedImmersion.lift _ _ he.le),IsClosedImmersion.lift_fac _ _ _⟩

end IsoComm.V23.Layers
