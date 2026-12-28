import Proof.V24UpperStratum
import Proof.V24UpperStalks

/-! # Lemma 4.7 on the geometric diagonal stratum

The first inverse image is along the open inclusion into the original
affine scheme. It acts on the derived category of underlying abelian
sheaves before cohomology is taken. The second inverse image is along
the closed immersion of the stratum. The two invariant sheaves are
equalizers for precisely the input actions on the respective complexes.
-/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry DerivedCategory
open V19 V19.Cx V19.Stratum Sheaves Parts
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
open V19.Hilb V19.Hilb.Compare V19.Hilb.External

abbrev along (a : ℤ) :
    DerivedCategory (ambient n m).Modules ⥤ AbSheaf (openPart s).toScheme.toTopCat :=
  restrictedH (ambient n m) (openMap s) (stratumMap s) a

abbrev fixedAlong (a : ℤ) {K : DerivedCategory (ambient n m).Modules}
    (u : Orderings m → (K ⟶ K)) :=
  fixedSheaf (fun σ => (along s a).map (u σ))

theorem push_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) ≤ a) :
    IsZero ((along s a).obj (push5 n m)) := by
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine restrictedH_zero (ambient n m) (openMap s) (stratumMap s) (q : ℤ) (push5 n m) ?_
  intro z
  exact push_at (stratumPrime s z) (by rw [rank_stratum]; exact hr) q
    (by rw [rank_stratum]; omega)

theorem push_fixed_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) - 1 ≤ a) :
    IsZero (fixedAlong s a (geometricS n (m:=m))) := by
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine restrictedH_fixed (ambient n m) (openMap s) (stratumMap s) (q : ℤ)
    (geometricS n (m:=m)) ?_
  intro z
  exact push_fixed_at (stratumPrime s z) (by rw [rank_stratum]; exact hr) q
    (by rw [rank_stratum]; omega)

theorem covariants_fixed_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) - 1 ≤ a) :
    IsZero (fixedAlong s a (fun σ => operator (permute n σ).map)) := by
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine restrictedH_fixed (ambient n m) (openMap s) (stratumMap s) (q : ℤ)
    (fun σ : Orderings m => operator (permute n σ).map) ?_
  intro z
  exact covariants_fixed_at (stratumPrime s z) (by rw [rank_stratum]; exact hr) q
    (by rw [rank_stratum]; omega)

/-- The three vanishings in Lemma 4.7 hold for every stratum of rank at least two,
including the mixed strata in the statement of the lemma. -/
theorem lemma47_push (hr : 2 ≤ s.rank) :
    (∀ a : ℤ, (s.rank : ℤ) ≤ a → IsZero ((along s a).obj (push5 n m))) ∧
    (∀ a : ℤ, (s.rank : ℤ) - 1 ≤ a →
      IsZero (fixedAlong s a (geometricS n (m:=m)))) ∧
    (∀ a : ℤ, (s.rank : ℤ) - 1 ≤ a →
      IsZero (fixedAlong s a (fun σ => operator (permute n σ).map))) :=
  ⟨push_upper s hr,push_fixed_upper s hr,covariants_fixed_upper s hr⟩

end IsoComm.V23.Upper
