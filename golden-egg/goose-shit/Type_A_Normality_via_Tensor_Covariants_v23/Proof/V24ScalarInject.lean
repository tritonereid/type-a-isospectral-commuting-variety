import Proof.V24ScalarShift

/-! # Algebraic independence of the two scalar parts over the traceless ring -/

noncomputable section
namespace IsoComm.V23.Scalars
open Matrix MvPolynomial Points
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

abbrev atSL (p : Param n) := (value p).toRingHom.comp (slIncl n).toRingHom

lemma evaluate (hn : 0 < n) (p : Param n) (t : Bool → ℂ) (P : MvPolynomial Bool (CoordSL n)) :
    value (translate (center p) t) (expand n P) =
      MvPolynomial.eval t (MvPolynomial.map (atSL p) P) := by
  let φ := (value (translate (center p) t)).toRingHom
  have hc : φ.comp (slIncl n).toRingHom = atSL p :=
    RingHom.ext fun f => fixed hn p t f
  have hx : (fun i => φ (coefficient n i)) = t := funext (mean hn p t)
  change φ (eval₂Hom _ (coefficient n) P) = _
  rw [map_eval₂Hom,hc,hx,eval_map]
  rfl

theorem injective (hn : 0 < n) : Function.Injective (expand n) := by
  intro P Q h
  have he (p : Param n) : MvPolynomial.map (atSL p) P = MvPolynomial.map (atSL p) Q := by
    apply MvPolynomial.funext
    intro t
    rw [← evaluate hn p t,← evaluate hn p t,h]
  apply MvPolynomial.ext
  intro d
  apply Subtype.ext
  funext p
  have hh := congrArg (fun B : MvPolynomial Bool ℂ => B.coeff d) (he p)
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map] at hh
  exact hh

end IsoComm.V23.Scalars
