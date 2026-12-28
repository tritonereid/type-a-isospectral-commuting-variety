import Proof.V24FiberBoundDirect
import Proof.V24RingedDerived
import Proof.V23AtlasFormula

/-!
# Vanishing of the last degree in the geometric transform

For positive m the ordered tuple has nonempty support at every prime.
Thus the fiber dimension is at most m-1 on the entire target.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open V19 V19.Cech V19.Cech.Direct V19.Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open V19.Cx V19.Hilb V19.Hilb.Glued
variable {n m : ℕ}

lemma strict_bound (p : PrimeSpectrum (R n m)) (hm : 0 < m) :
    (PrimeStratum p.asIdeal).pfiber < m := by
  let k : Fin m := ⟨0,hm⟩
  let s := PrimeStratum p.asIdeal
  exact Nat.sub_lt hm (Finset.card_pos.mpr ⟨s.p k,(s.mem_ps _).mpr ⟨k,rfl⟩⟩)

variable (M : (Glued.ordered n m).Modules) [M.IsQuasicoherent]

theorem global_zero (hm : 0 < m) (a : ℕ) (ha : m ≤ a) :
    IsZero ((homologyFunctor _ (a : ℤ)).obj (Affine.push (pr₂ n m) M)) := by
  apply (Ringed.underlying_zero_iff (R:=(Spec (.of (R n m))).ringCatSheaf) _).mpr
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro p
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr
    (ModuleCat.isZero_iff_subsingleton.mp
      (above_partition p M a ((strict_bound p hm).trans_le ha)))

theorem higher_global (hm : 0 < m) (a : ℕ) (ha : m ≤ a) :
    IsZero ((higher n m a).obj M) :=
  (global_zero M hm a ha).of_iso
    (Support.onSingleCohomology (Scheme.Modules.pushforward (pr₂ n m)) M a).symm

theorem direct_le (hm : 0 < m) : (Affine.push (pr₂ n m) M).IsLE ((m : ℤ) - 1) := by
  apply (isLE_iff _ _).mpr
  intro a ha
  obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  exact global_zero M hm a (by omega)

/-- The geometric vanishing used in Theorem 5.2. -/
theorem push5_top (n m : ℕ) (hm : 0 < m) :
    IsZero ((homologyFunctor _ (m : ℤ)).obj (Sheaves.push5 n m)) :=
  global_zero (Geometric.five n m) hm m le_rfl

theorem push5_le (n m : ℕ) (hm : 0 < m) :
    (Sheaves.push5 n m).IsLE ((m : ℤ) - 1) :=
  direct_le (Geometric.five n m) hm

end IsoComm.V23.FiberBound
