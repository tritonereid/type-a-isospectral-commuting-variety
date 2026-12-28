import Proof.V24SingleMarkFirstPush
import Proof.V23Strata
import Proof.V19CovGeoFiber
import Proof.V19DepthRank

/-!
# The remaining case after equation (7)

The open is the intersection of the rank layer with the complement
of the other diagonal unions. It contains the whole stratum when
exactly one of the auxiliary marks is incident. The scheme fiber
dimension can be evaluated at any prime to select this case.
-/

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


open CategoryTheory.Limits

abbrev firstLayer (n r : ℕ) (i : Fin m) :=
  Parts.U m n r ⊓ firstOpen n {i}

abbrev secondLayer (n r : ℕ) (i : Fin m) :=
  Parts.U n m r ⊓ awayFromOthers n {i}

variable {α : Type} [DecidableEq α]

theorem first_layer_mem {s : Stratum m n α} (hi : s.swap.hits ⊆ {i}) :
    s.locus ⊆ (firstLayer n s.rank i).carrier := by
  intro p hp
  refine ⟨(PrimeStratum p.asIdeal).rank_mono (show
    (PrimeStratum p.asIdeal).diagonal = s.diagonal from hp).le,(mem_firstOpen p).mpr ?_⟩
  intro j hj
  obtain ⟨k,hk⟩ := ((PrimeStratum p.asIdeal).swap.mem_hits j).mp hj
  exact hi ((s.swap.mem_hits j).mpr ⟨k,((s.mem_locus p).mp hp (.inr k) (.inl j)).mp hk⟩)

theorem second_layer_mem {s : Stratum n m α} (hi : s.hits ⊆ {i}) :
    s.locus ⊆ (secondLayer n s.rank i).carrier :=
  fun p hp => ⟨(PrimeStratum p.asIdeal).rank_mono (show
    (PrimeStratum p.asIdeal).diagonal = s.diagonal from hp).le,on_stratum p hi hp⟩

lemma single_zero {C : Type 1} [Category.{0} C] [Abelian C]
    {L : DerivedCategory C} {M : C} (e : L ≅ (singleFunctor _ 0).obj M)
    (a : ℤ) (ha : a ≠ 0) : IsZero ((homologyFunctor _ a).obj L) := by
  refine IsZero.of_iso ?_ ((homologyFunctor _ a).mapIso e)
  rcases lt_or_gt_of_ne ha with h|h
  · exact (isGE_iff _ 0).mp (inferInstanceAs (((singleFunctor _ 0).obj M).IsGE 0)) a h
  · exact (isLE_iff _ 0).mp (inferInstanceAs (((singleFunctor _ 0).obj M).IsLE 0)) a h

abbrev firstAt (n r : ℕ) (i : Fin m) :=
  (restrictDerived (firstLayer n r i)).obj (Sheaves.push6 m n)

abbrev secondAt (n r : ℕ) (i : Fin m) :=
  (restrictDerived (secondLayer n r i)).obj (Sheaves.push6Swap n m)

def firstCalculation (n r : ℕ) (i : Fin m) :
    firstAt n r i ≅ (singleFunctor _ 0).obj ((firstIdeal n i).restrict (firstLayer n r i).ι) :=
  firstOpenPush i inf_le_right

def secondCalculation (n r : ℕ) (i : Fin m) :
    secondAt n r i ≅ (singleFunctor _ 0).obj ((diagonalIdeal n i).restrict (secondLayer n r i).ι) :=
  openPush i inf_le_right

theorem first_layer (s : Stratum m n α) (hm : ∃ k i, s.p k = s.z i)
    (h : s.pfiber + 1 = s.rank) :
    Function.Injective s.z ∧ ∃ i, s.swap.hits = {i} ∧
      s.locus ⊆ (firstLayer n s.rank i).carrier ∧
      ∀ a : ℤ, a ≠ 0 → IsZero ((homologyFunctor _ a).obj (firstAt n s.rank i)) := by
  obtain ⟨he,hz⟩ := s.fiber_max hm h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he
  exact ⟨hz,i,hi,first_layer_mem hi.le,single_zero (firstCalculation n s.rank i)⟩

theorem second_layer (s : Stratum n m α) (hm : ∃ k i, s.p k = s.z i)
    (h : s.zfiber + 1 = s.rank) :
    Function.Injective s.p ∧ ∃ i, s.hits = {i} ∧
      s.locus ⊆ (secondLayer n s.rank i).carrier ∧
      ∀ a : ℤ, a ≠ 0 → IsZero ((homologyFunctor _ a).obj (secondAt n s.rank i)) := by
  obtain ⟨k,j,hkj⟩ := hm
  obtain ⟨he,hp⟩ := s.swap.fiber_max ⟨j,k,hkj.symm⟩
    ((congrArg (· + 1) s.swap_fiber).trans (h.trans s.swap_rank.symm))
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp he
  exact ⟨hp,i,hi,second_layer_mem (s := s) hi.le,single_zero (secondCalculation n s.rank i)⟩


end IsoComm.V23.SingleMark
