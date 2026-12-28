import Proof.V24ScalarInject
import Proof.V24ScalarSurj

/-! # The two scalar parts split off from the reduced image closures -/

noncomputable section
namespace IsoComm.V23.Scalars
open Matrix MvPolynomial Points
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

def decompose (hn : 0 < n) : MvPolynomial Bool (CoordSL n) ≃ₐ[ℂ] Coord n :=
  AlgEquiv.ofBijective (expand n) ⟨injective hn,surjective n⟩

def slCoordinate (hn : 0 < n) : slRing n ≃ₐ[ℂ] CoordSL n :=
  ((Ideal.quotientEquivAlgOfEq ℂ ((closure_sl n hn).trans (radical_slEquations n))).trans
    (reducedEquiv (Subtype.val : SLPoint n → Point n))).trans (slPointEquiv hn).symm

theorem sl_domain (hn : 0 < n) : IsDomain (slRing n) :=
  (slCoordinate hn).injective.isDomain (slCoordinate hn)

/-- The coordinate algebra of the GL image is a polynomial algebra in
the two mean eigenvalues over the coordinate algebra of the SL image. -/
def product (hn : 0 < n) : MvPolynomial Bool (slRing n) ≃ₐ[ℂ] glRing n :=
  ((MvPolynomial.mapAlgEquiv Bool (slCoordinate hn)).trans (decompose hn)).trans
    (coordinate n).symm

def projection (hn : 0 < n) : slRing n →+* glRing n :=
  (product hn).toRingEquiv.toRingHom.comp C

lemma projection_formula (hn : 0 < n) (a : slRing n) :
    coordinate n (projection hn a) = slIncl n (slCoordinate hn a) := by
  change coordinate n ((coordinate n).symm (expand n
    (MvPolynomial.mapAlgEquiv Bool (slCoordinate hn) (C a)))) = _
  rw [AlgEquiv.apply_symm_apply,MvPolynomial.mapAlgEquiv_apply,map_C,expand_C]
  rfl

lemma product_X (hn : 0 < n) (i : Bool) :
    coordinate n (product hn (X i)) = coefficient n i := by
  change coordinate n ((coordinate n).symm (expand n
    (MvPolynomial.mapAlgEquiv Bool (slCoordinate hn) (X i)))) = _
  rw [AlgEquiv.apply_symm_apply,MvPolynomial.mapAlgEquiv_apply,map_X,expand_X]

end IsoComm.V23.Scalars
