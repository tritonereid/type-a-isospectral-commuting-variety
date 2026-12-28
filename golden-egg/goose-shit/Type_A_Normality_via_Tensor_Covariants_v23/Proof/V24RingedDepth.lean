import Proof.V24RingedLower
import Proof.V24StratumDepth

/-!
# Depth and first-page bounds with module-valued support cohomology

The comparison is valid in every integer degree. In particular it transfers
both ranges of the first page of (9), with the ring action retained.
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
open V19 V19.Hilb V19.Hilb.Glued V19.Cx V19.Cech.Balance

variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

theorem localSheaf_zero_iff (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ) :
    IsZero (localSheaf s Z a) ↔ IsZero (Support.localSheaf s Z a) :=
  onPart_zero_iff _ _ _ (stratum_complement s) Z a

/-- The depth criterion of Remark 4.6 for coherent modules on the ambient affine space. -/
theorem remark46 (F : Type) [AddCommGroup F] [Module (R n m) F] [Module.Finite (R n m) F]
    (c : ℤ) :
    (c.toNat : ℕ∞) ≤ stratumDepth s F ↔
      ∀ a : ℤ, a < c → IsZero (localSheaf s (Support.degreeZero (n:=n) (m:=m) F) a) := by
  rw [Support.depth_iff_localSheaf s F c]
  exact forall_congr' fun a => forall_congr' fun _ => (localSheaf_zero_iff s _ a).symm

theorem page9 (d : ℕ) :
    (∀ a : ℤ, a < (s.rank : ℤ) - d →
      IsZero (localSheaf s (Support.degreeZero (n:=n) (m:=m) (term n m d)) a)) ∧
    (Function.Injective s.z → ∀ a : ℤ, a < 2 * ((s.rank : ℤ) - d) →
      IsZero (localSheaf s (Support.degreeZero (n:=n) (m:=m) (term n m d)) a)) :=
  ⟨fun a ha => (localSheaf_zero_iff s _ a).mpr ((Support.page9 s d).1 a ha),
    fun h a ha => (localSheaf_zero_iff s _ a).mpr ((Support.page9 s d).2 h a ha)⟩

end IsoComm.V23.Ringed
