import Proof.V24TestPushAverage
import Proof.V24TestPushOperator

/-!
# Equivariant Hom vanishing in the reverse direction of Proposition 5.1

The source is degree r-1 of the restricted derived covariants. The
target is degree r of the actual supported direct image in (5).
Both are module sheaves on the stratum for the inverse image of the
ambient structure sheaf. The operators are the input permutation and
polynomial actions of the paper.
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
open AlgebraicGeometry Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Cx
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)
open V19.Hilb.Geometric V19.Hilb.Smooth V19.Hilb.External V19.Hilb.Compare Sheaves

abbrev target := (F s).obj (Geometric.five n m)
abbrev sourceS (σ : Orderings m) : source s ⟶ source s :=
  restrictedS s ((s.rank:ℤ)-1) σ
abbrev sourceQ (p : R n m) : source s ⟶ source s :=
  (Ringed.along s ((s.rank:ℤ)-1)).map (operator (Cx.multiply p).map)
abbrev targetS (σ : Orderings m) : target s ⟶ target s :=
  (F s).map (Geometric.perm n σ)
abbrev targetQ (p : R n m) : target s ⟶ target s :=
  (F s).map (Geometric.poly p)

variable (hr : 2 ≤ s.rank) (u : source s ⟶ target s)
    (hS : ∀ σ, sourceS s σ ≫ u = u ≫ targetS s σ)
    (hQ : ∀ p, sourceQ s p ≫ u = u ≫ targetQ s p)

include hr hS in
theorem evaluation_zero : u ≫ (F s).map (Tests.evOne n m) = 0 :=
  eval_killed (F s) (reynolds s _) u hS (invariants_zero s hr _ le_rfl)

include hr hS hQ in
theorem reverse : u = 0 :=
  stable s u (evaluation_zero s hr u hS) (fun p => ⟨sourceQ s p,(hQ p).symm⟩)

/-- The group of morphisms intertwining both sets of input operators. -/
def equivariantHom : AddSubgroup (source s ⟶ target s) where
  carrier := {v | (∀ σ, sourceS s σ ≫ v = v ≫ targetS s σ) ∧
                  (∀ p, sourceQ s p ≫ v = v ≫ targetQ s p)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨fs,fq⟩ ⟨gs,gq⟩
    exact ⟨fun σ => by rw [Preadditive.comp_add,fs,gs,Preadditive.add_comp],
      fun p => by rw [Preadditive.comp_add,fq,gq,Preadditive.add_comp]⟩
  neg_mem' := by
    rintro f ⟨fs,fq⟩
    exact ⟨fun σ => by rw [Preadditive.comp_neg,fs,Preadditive.neg_comp],
      fun p => by rw [Preadditive.comp_neg,fq,Preadditive.neg_comp]⟩

include hr in
theorem hom_vanishes : equivariantHom s = ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  exact reverse s hr v hv.1 hv.2

end IsoComm.V23.TestPush
