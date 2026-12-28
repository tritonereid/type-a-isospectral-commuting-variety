import Proof.V24StratumDepth
import Proof.V24UpperMain
import Proof.V19LocalCov
import Proof.V19LocalTwist

/-! # The four cohomological bounds in equation (8)

For the two lower bounds we use independent local calculations on
the two complexes. Neither lower bound uses Proposition 5.1.
-/

noncomputable section
namespace IsoComm.V23.Comparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Compare
open Sheaves Support
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 690000
set_option synthInstance.maxHeartbeats 90000
variable {n m : ℕ} {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev associatedPlus {A : CommRingCat.{0}} (K : Hyper.Complex A) :
    DerivedCategory.Plus (Spec A).Modules :=
  DerivedCategory.Plus.Q.obj
    ((tilde.functor A).mapCochainComplexPlus.obj (extendPlus (R:=A) K))

abbrev covPlus (n m : ℕ) := associatedPlus (A:=ring n m) (C n m)

abbrev transformPlus (n m : ℕ) : DerivedCategory.Plus (ambient n m).Modules :=
  (pushforward (pr₂ n m)).rightDerivedFunctorPlus.obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (Geometric.five n m))

lemma cov_lower (a : ℤ) (ha : a < s.rank) :
    IsZero (localSheaf s (covPlus n m) a) := by
  refine (localSheaf_iff _ _ _).mpr (fun x => ?_)
  exact supported_zero (R:=ring n m) x.val s.diagonal a (C n m) _
    (Iso.refl _) (s.cov_localH _ x.property a ha)

lemma transform_lower (a : ℤ) (ha : a < s.rank) :
    IsZero (localSheaf s (transformPlus n m) a) := by
  refine (localSheaf_iff _ _ _).mpr (fun x => ?_)
  let e : object (T n m) ≅ push5 n m :=
    (Affine.sendIso (R:=ring n m) (model5 n m).derived).symm ≪≫ identify5 n m
  exact supported_zero (R:=ring n m) x.val s.diagonal a (T n m) _
    e (s.twist_localH x.val.asIdeal Finset.univ a ha)

lemma cov_at (p : PrimeSpectrum (R n m)) (a : ℕ) (h : 0 < a)
    (ha : (PrimeStratum p.asIdeal).rank ≤ a) :
    Subsingleton ↥((Upper.atPoint p a).obj (covariants n m)) := by
  apply (Affine.onStalk (R:=ring n m) p a (C n m)).toEquiv.subsingleton_congr.mpr
  apply Module.notMem_support_iff.mp
  intro hp
  have := Edge.cov_support a h p hp
  omega

lemma cov_upper (hr : 2 ≤ s.rank) (a : ℤ) (ha : (s.rank : ℤ) ≤ a) :
    IsZero ((Upper.along s a).obj (covariants n m)) := by
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a by omega)
  refine Upper.restrictedH_zero (ambient n m) (Upper.openMap s) (Upper.stratumMap s) (q : ℤ)
    (covariants n m) ?_
  intro z
  exact cov_at (Upper.stratumPrime s z) q (by omega) (by rw [Upper.rank_stratum]; omega)

theorem equation8 (hr : 2 ≤ s.rank) :
    (∀ a : ℤ, (s.rank : ℤ) ≤ a →
      IsZero ((Upper.along s a).obj (covariants n m)) ∧
      IsZero ((Upper.along s a).obj (push5 n m))) ∧
    (∀ a : ℤ, a < s.rank →
      IsZero (localSheaf s (covPlus n m) a) ∧
      IsZero (localSheaf s (transformPlus n m) a)) :=
  ⟨fun a ha => ⟨cov_upper s hr a ha,Upper.push_upper s hr a ha⟩,
   fun a ha => ⟨cov_lower s a ha,transform_lower s a ha⟩⟩

end IsoComm.V23.Comparison
