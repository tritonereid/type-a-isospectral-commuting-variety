import Proof.V19Move
import Proof.V19DepthOperators
import Proof.V19CovEdgeNat

/-!
# Global edge-depth tests over unions of strata
-/

noncomputable section
namespace IsoComm.V19.Edge
open CategoryTheory Hilb Cx Stratum Depth Hyper
open scoped Classical
set_option synthInstance.maxHeartbeats 125000
variable {n m : ℕ} {r : ℕ} (N : ModuleCat.{0} (R n m))
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)

lemma flat_global (P : Ideal (R n m)) (M : Type) [AddCommGroup M]
    [Module (B n m) M] [Module (R n m) M] [IsScalarTower (B n m) (R n m) M]
    [Module.Flat (B n m) M] :
    ((PrimeStratum P).rank : ℕ∞) ≤ P.depth (ModuleCat.of (R n m) M) := by
  let s := PrimeStratum P
  have hr := s.regular_of_byFlat M
  have hm : ∀ p ∈ s.equations.map (byMap n m), p ∈ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact prime_diagonal_le P (s.equations_mem hq)
  simpa only [List.length_map,equations_length] using Acyclic.depth_of_regular
    P (ModuleCat.of (R n m) M) _ hm hr

lemma flat_pi (P : Ideal (R n m)) {ι : Type} [Fintype ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module (R n m) (M i)]
    (h : ∀ i, ((PrimeStratum P).rank : ℕ∞) ≤ P.depth (ModuleCat.of (R n m) (M i))) :
    ((PrimeStratum P).rank : ℕ∞) ≤ P.depth (ModuleCat.of (R n m) (∀ i, M i)) := by
  refine sum_depth P (fun i => LinearMap.proj i) (fun i => LinearMap.single _ M i) ?_ h
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  exact Finset.univ_sum_single x

theorem twist_prime (P : Ideal (R n m)) (J : Finset (Fin n)) (j : ℕ) :
    ((PrimeStratum P).rank : ℕ∞) ≤ P.depth ((twist m J).complex.X j) := by
  apply flat_pi P (fun D : Cell (count n m) (j+1) => ↥((twist m J).part D.val))
  intro D
  have hD : D.val.Nonempty := Finset.card_pos.mp (by rw [D.property];omega)
  rw [Cech.Cover.part_eq _ hD]
  have := flat_operators D.val hD J
  exact flat_global P (operators D.val J)

theorem plain_prime (P : Ideal (R n m)) (J : Finset (Fin n)) (j : ℕ) :
    ((PrimeStratum P).rank : ℕ∞) ≤ P.depth ((plain m J).complex.X j) := by
  apply flat_pi P (fun D : Cell (count n m) (j+1) => ↥((plain m J).part D.val))
  intro D
  have hD : D.val.Nonempty := Finset.card_pos.mp (by rw [D.property];omega)
  rw [Cech.Cover.part_eq _ hD]
  have := flat_sections D.val hD J
  exact flat_global P (sections D.val J)

include hs

theorem twist_depth (J : Finset (Fin n)) (j : ℕ) :
    (r : ℕ∞) ≤ N.depth ((twist m J).complex.X j) :=
  Hull.depth_of_support N _ r fun p hp => (Nat.cast_le.mpr (hs p hp)).trans (twist_prime _ _ _)

theorem plain_depth (J : Finset (Fin n)) (j : ℕ) :
    (r : ℕ∞) ≤ N.depth ((plain m J).complex.X j) :=
  Hull.depth_of_support N _ r fun p hp => (Nat.cast_le.mpr (hs p hp)).trans (plain_prime _ _ _)

variable [NeZero n]

theorem cov_depth (j : ℕ) : ((r-j : ℕ) : ℕ∞) ≤ N.depth ((covCube n m).complex.X j) := by
  apply Hull.depth_of_support
  intro p hp
  apply le_trans _ ((PrimeStratum p.asIdeal).term_global _ (prime_diagonal_le _) j)
  exact Nat.cast_le.mpr ((Nat.sub_le_sub_right (hs p hp) j).trans (PrimeStratum p.asIdeal).le_bound)

theorem cov_strict (hz : ∀ p ∈ Module.support (R n m) N, (PrimeStratum p.asIdeal).rank = r →
    Function.Injective (PrimeStratum p.asIdeal).z) (j : ℕ) (hj : j < r) :
    (↑(r-j+1) : ℕ∞) ≤ N.depth ((covCube n m).complex.X j) := by
  apply Hull.depth_of_support
  intro p hp
  apply le_trans _ ((PrimeStratum p.asIdeal).term_global _ (prime_diagonal_le _) j)
  apply Nat.cast_le.mpr
  rcases (hs p hp).eq_or_lt with e|e
  · rw [(PrimeStratum p.asIdeal).bound_of_inj (hz p hp e.symm)]
    omega
  · exact le_trans (by omega : r-j+1 ≤ (PrimeStratum p.asIdeal).rank - j)
      (PrimeStratum p.asIdeal).le_bound


open DerivedCategory
attribute [local instance] HasDerivedCategory.standard

omit hs [NeZero n] in
theorem global_lower (Y : Hyper.Complex (R n m))
    (hd : ∀ j : ℕ, (↑(r-j) : ℕ∞) ≤ N.depth (Y.X j)) (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image Y) := by
  apply derived.{0,1,0} (Y.extend ComplexShape.embeddingUpNat) 0 N a
  intro i d hi h
  have e : ComplexShape.embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg hi
  let u := Y.extendXIso ComplexShape.embeddingUpNat e
  apply ModuleCat.subsingleton_ext_of_lt_depth
  rw [ModuleCat.depth_eq_of_linearEquiv (LinearEquiv.refl _ N) u.toLinearEquiv]
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (show d < r-i.toNat by omega)) (hd _)

theorem cov_lower (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image (covCube n m).complex) :=
  global_lower N _ (cov_depth N hs) a ha

omit [NeZero n] in
theorem plain_lower (J : Finset (Fin n)) (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image (plain m J).complex) :=
  global_lower N _ (fun j => (Nat.cast_le.mpr (Nat.sub_le r j)).trans (plain_depth N hs J j)) a ha

omit [NeZero n] in
theorem twist_lower (J : Finset (Fin n)) (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image (twist m J).complex) :=
  global_lower N _ (fun j => (Nat.cast_le.mpr (Nat.sub_le r j)).trans (twist_depth N hs J j)) a ha

end IsoComm.V19.Edge
