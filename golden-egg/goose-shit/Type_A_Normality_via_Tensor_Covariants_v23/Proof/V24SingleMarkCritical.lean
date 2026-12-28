import Proof.V24SingleMarkLayer
import Proof.V23Natural
import Proof.V23LocalSupportStalk

/-! # Stalk consequences of the single-mark calculation -/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


open CategoryTheory.Limits Scheme.Modules

lemma vanish_stalk {X : Scheme.{0}} {V : X.Opens} (x : X) (hx : x ∈ V)
    (K : DerivedCategory X.Modules) (a : ℤ)
    (h : IsZero ((homologyFunctor _ a).obj ((restrictDerived V).obj K))) :
    IsZero ((Support.linearStalk x).obj ((homologyFunctor _ a).obj K)) := by
  let M := (homologyFunctor _ a).obj K
  have hm : IsZero (M.restrict V.ι) :=
    h.of_iso ((IsoComm.V23.Affine.derivedH (restrictFunctor V.ι) a).app K).symm
  let y : V.toScheme := ⟨x,hx⟩
  have hs : IsZero ((stalk x).obj M) :=
    ((stalk y).map_isZero hm).of_iso ((restrictStalkNatIso V.ι y).app M).symm
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp hs)

variable {α : Type} [DecidableEq α]

theorem first_stalk (s : Stratum m n α) (hm : ∃ k i, s.p k = s.z i)
    (he : s.pfiber + 1 = s.rank) (p : PrimeSpectrum (R m n)) (hp : p ∈ s.locus)
    (a : ℤ) (ha : a ≠ 0) :
    IsZero ((Support.linearStalk (X := Parts.space m n) p).obj
      ((homologyFunctor _ a).obj (Sheaves.push6 m n))) := by
  obtain ⟨_,i,_,hi,hz⟩ := first_layer s hm he
  exact vanish_stalk (V := firstLayer n s.rank i) p (hi hp) _ a (hz a ha)

theorem second_stalk (s : Stratum n m α) (hm : ∃ k i, s.p k = s.z i)
    (he : s.zfiber + 1 = s.rank) (p : PrimeSpectrum (R n m)) (hp : p ∈ s.locus)
    (a : ℤ) (ha : a ≠ 0) :
    IsZero ((Support.linearStalk (X := Parts.space n m) p).obj
      ((homologyFunctor _ a).obj (Sheaves.push6Swap n m))) := by
  obtain ⟨_,i,_,hi,hz⟩ := second_layer s hm he
  exact vanish_stalk (V := secondLayer n s.rank i) p (hi hp) _ a (hz a ha)

theorem critical (p : PrimeSpectrum (R m n)) (hm : ∃ k i,
      (PrimeStratum p.asIdeal).p k = (PrimeStratum p.asIdeal).z i)
    (hr : 2 ≤ (PrimeStratum p.asIdeal).rank)
    (he : topologicalKrullDim ((pr₂ m n).fiber p) + 1 =
      ((PrimeStratum p.asIdeal).rank : WithBot ℕ∞))
    (a : ℤ) (ha : ((PrimeStratum p.asIdeal).rank : ℤ) - 1 ≤ a) :
    IsZero ((Support.linearStalk (X := Parts.space m n) p).obj
      ((homologyFunctor _ a).obj (Sheaves.push6 m n))) := by
  have h : (PrimeStratum p.asIdeal).pfiber + 1 = (PrimeStratum p.asIdeal).rank := by
    apply Nat.cast_injective (R := WithBot ℕ∞)
    rw [Nat.cast_add,Nat.cast_one,← dimension_fiber p]
    exact he
  exact first_stalk _ hm h p (Stratum.prime_mem p) a (by omega)


end IsoComm.V23.SingleMark
