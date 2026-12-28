import Proof.V24RingedRestriction
import Proof.V24RingedFixed
import Proof.V24UpperMain

/-!
# Lemma 4.7 over the inverse image structure sheaf

The invariant objects are equalizers in the category of modules over
the restricted ring. Their underlying abelian sheaves agree with the
invariant sheaves calculated from the input actions of the two complexes.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000

section
variable {X Y W : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (i : W ⟶ Y)
  (a : ℤ) {K : DerivedCategory X.Modules} {ι : Type} [Finite ι] (u : ι → (K ⟶ K))

def fixedForget :
    under (fixed (fun t => (restrictedH j i a).map (u t))) ≅
      Upper.fixedSheaf (fun t => (Upper.restrictedH X j.base i.base a).map (u t)) :=
  fixedIso (fun t => (restrictedH j i a).map (u t)) (SheafOfModules.toSheaf (ring i))
    (fun t => (Upper.restrictedH X j.base i.base a).map (u t))
    ((restrictedForget j i a).app K)
    (fun t => (restrictedForget j i a).hom.naturality (u t))

theorem fixed_zero_iff :
    IsZero (fixed (fun t => (restrictedH j i a).map (u t))) ↔
      IsZero (Upper.fixedSheaf (fun t => (Upper.restrictedH X j.base i.base a).map (u t))) := by
  rw [underlying_zero_iff]
  exact ⟨fun h => h.of_iso (fixedForget j i a u).symm,
    fun h => h.of_iso (fixedForget j i a u)⟩

end

open V19 V19.Cx V19.Stratum Sheaves Parts
open V19.Hilb V19.Hilb.Compare V19.Hilb.External

variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev along (a : ℤ) : DerivedCategory (ambient n m).Modules ⥤ Modules (inclusion s) :=
  restrictedH (U n m s.rank).ι (inclusion s) a

abbrev fixedAlong (a : ℤ) {K : DerivedCategory (ambient n m).Modules}
    (u : Orderings m → (K ⟶ K)) : Modules (inclusion s) :=
  fixed (fun σ => (along s a).map (u σ))

theorem push_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) ≤ a) :
    IsZero ((along s a).obj (push5 n m)) :=
  (restriction_zero_iff (U n m s.rank).ι (inclusion s) (push5 n m) a).mpr
    (Upper.push_upper s hr a ha)

theorem push_fixed_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) - 1 ≤ a) :
    IsZero (fixedAlong s a (geometricS n (m:=m))) :=
  (fixed_zero_iff (U n m s.rank).ι (inclusion s) a (geometricS n (m:=m))).mpr
    (Upper.push_fixed_upper s hr a ha)

theorem covariants_fixed_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) - 1 ≤ a) :
    IsZero (fixedAlong s a (fun σ => operator (permute n σ).map)) :=
  (fixed_zero_iff (U n m s.rank).ι (inclusion s) a
    (fun σ : Orderings m => operator (permute n σ).map)).mpr
      (Upper.covariants_fixed_upper s hr a ha)

/-- Both bounds with invariants taken in the module category itself. -/
theorem lemma47 (hr : 2 ≤ s.rank) :
    (∀ a : ℤ, (s.rank : ℤ) ≤ a → IsZero ((along s a).obj (push5 n m))) ∧
    (∀ a : ℤ, (s.rank : ℤ) - 1 ≤ a →
      IsZero (fixedAlong s a (geometricS n (m:=m)))) ∧
    (∀ a : ℤ, (s.rank : ℤ) - 1 ≤ a →
      IsZero (fixedAlong s a (fun σ => operator (permute n σ).map))) :=
  ⟨push_upper s hr, push_fixed_upper s hr, covariants_fixed_upper s hr⟩

end IsoComm.V23.Ringed
