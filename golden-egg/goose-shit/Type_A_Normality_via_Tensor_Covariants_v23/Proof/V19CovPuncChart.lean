import Proof.V19CovPuncField
import Proof.V19CxFrameNatural

/-!
# The geometric fibre equation on reduced test algebras

We test the Hilbert–Chow equality on all geometric points and use
reducedness to descend the equations. This realizes the profile functor
on each of the affine Hilbert charts.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {k T L ι : Type}
    [Field k] [Algebra ℂ k] [CommRing T] [Algebra k T] [Algebra ℂ T] [IsScalarTower ℂ k T]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (a : ↥S) (f : A S →ₐ[ℂ] T) (u : R n m →ₐ[ℂ] k)

def liesOver (f : A S →ₐ[ℂ] T) (u : R n m →ₐ[ℂ] k) : Prop :=
  ∀ r : Symmetric.B n m, f (Symmetric.chow S r) = algebraMap k T (u r.val)

lemma lies_over_spectators (h : liesOver f u) :
    spectators f ((IsScalarTower.toAlgHom ℂ k T).comp u) :=
  fun i => ⟨h ⟨zx m i,fun σ => q_zx σ i⟩,h ⟨zy m i,fun σ => q_zy σ i⟩⟩

lemma point_family (a : ↥S) (f : A S →ₐ[ℂ] T) : Family T (Frame.point a f).1.val :=
  ⟨Module.Finite.equiv (pointBasis a f),Module.Projective.of_equiv' (pointBasis a f)⟩

variable [Field L] [Algebra k L] [Algebra ℂ L] [IsScalarTower ℂ k L]

lemma tuple_map (hv : ∀ j, c (v j) = tuple u j) (p : Plane L) :
    weights L c (multiplicities v) p =
      ∑ j, MvPolynomial.eval (tuple ((IsScalarTower.toAlgHom ℂ k L).comp u) j) p := by
  rw [weight_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv]
  have he : values L (tuple u j) = tuple ((IsScalarTower.toAlgHom ℂ k L).comp u) j := by
    funext s
    fin_cases s <;> rfl
  rw [he]

lemma chart_test [IsAlgClosed L] [CharZero L] (hv : ∀ j, c (v j) = tuple u j)
    (g : T →ₐ[k] L) (hz : spectators f ((IsScalarTower.toAlgHom ℂ k T).comp u)) :
    (∀ r : Symmetric.B n m, g (f (Symmetric.chow S r)) = algebraMap k L (u r.val)) ↔
      traceTest c (multiplicities v) (extend g (Frame.point a f).1.val) := by
  let f' := (g.restrictScalars ℂ).comp f
  let u' := (IsScalarTower.toAlgHom ℂ k L).comp u
  have hz' : spectators f' u' := by
    intro i
    exact ⟨(congrArg g (hz i).1).trans (g.commutes _),
      (congrArg g (hz i).2).trans (g.commutes _)⟩
  change Cycle.representative f' u' ↔ _
  rw [field_iff a,and_iff_right hz']
  have he : (Frame.point a f').1.val = extend g (Frame.point a f).1.val := by
    rw [show f' = (g.restrictScalars ℂ).comp f from rfl,point_natural,transport_val]
    rfl
  rw [he]
  exact forall_congr' fun p => Iff.symm (by rw [tuple_map u hv])

theorem reduced_chart_iff [IsReduced T] (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) :
    liesOver f u ↔ spectators f ((IsScalarTower.toAlgHom ℂ k T).comp u) ∧
      profile c (multiplicities v) (Frame.point a f).1.val := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  rw [profile_iff hc (mult_pos v hs)]
  constructor
  · intro h
    have hz := lies_over_spectators f u h
    refine ⟨hz,point_family a f,fun L _ _ _ g => ?_⟩
    let : Algebra ℂ L := ((algebraMap k L).comp (algebraMap ℂ k)).toAlgebra
    have : IsScalarTower ℂ k L := .of_algebraMap_eq fun _ => rfl
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    exact (chart_test a f u hv g hz).mp fun r => (congrArg g (h r)).trans (g.commutes _)
  · rintro ⟨hz,_,h⟩ r
    apply sub_eq_zero.mp
    apply detect_zero (k:=k)
    intro L _ _ _ g
    let : Algebra ℂ L := ((algebraMap k L).comp (algebraMap ℂ k)).toAlgebra
    have : IsScalarTower ℂ k L := .of_algebraMap_eq fun _ => rfl
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    rw [map_sub,g.commutes,sub_eq_zero]
    exact (chart_test a f u hv g hz).mpr (h L g) r

end IsoComm.V19.Hilb.Punctual
