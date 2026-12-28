import Proof.V23Coordinate

/-! # Recovering arbitrary scalar parts of an ordered pair -/

noncomputable section
namespace IsoComm.V23.Scalars
open Matrix MvPolynomial Points
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

def coefficient (n : ℕ) : Bool → Coord n
  | false => ⟨_,scalarPart_x_mem n⟩
  | true => ⟨_,scalarPart_y_mem n⟩

def translate (p : Param n) (t : Bool → ℂ) : Param n :=
  (p.1,fun i => p.2.1 i + t false,fun i => p.2.2 i + t true)

lemma mean_add (hn : 0 < n) (a : Fin n → ℂ) (c : ℂ) :
    scalarPart (fun i => a i + c) = scalarPart a + c := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [scalarPart,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma centered (hn : 0 < n) (p : Param n) (t : Bool → ℂ) :
    center (translate p t) = center p := by
  simp only [center,translate,mean_add hn,add_sub_add_right_eq_sub]

lemma mean (hn : 0 < n) (p : Param n) (t : Bool → ℂ) (i : Bool) :
    (coefficient n i).val (translate (center p) t) = t i := by
  obtain ⟨ha,hb⟩ := traceless_center hn p
  rw [trace_x_eq_sum] at ha
  rw [trace_y_eq_sum] at hb
  cases i with
  | false =>
    change scalarPart (fun j => (center p).2.1 j + t false) = _
    rw [mean_add hn,scalarPart,ha,zero_div,zero_add]
  | true =>
    change scalarPart (fun j => (center p).2.2 j + t true) = _
    rw [mean_add hn,scalarPart,hb,zero_div,zero_add]

lemma fixed (hn : 0 < n) (p : Param n) (t : Bool → ℂ) (f : CoordSL n) :
    (slIncl n f).val (translate (center p) t) = f.val p := by
  change f.val _ = _
  rw [← sl_center_eq hn f (translate _ _),centered hn,sl_center_eq hn,sl_center_eq hn]

def expand (n : ℕ) : MvPolynomial Bool (CoordSL n) →ₐ[ℂ] Coord n where
  __ := MvPolynomial.eval₂Hom (slIncl n).toRingHom (coefficient n)
  commutes' r := by
    rw [MvPolynomial.algebraMap_apply]
    exact (MvPolynomial.eval₂Hom_C (slIncl n).toRingHom (coefficient n) _).trans
      ((slIncl n).commutes r)

lemma expand_C (f : CoordSL n) : expand n (C f) = slIncl n f :=
  MvPolynomial.eval₂Hom_C _ _ _

lemma expand_X (n : ℕ) (i : Bool) : expand n (X i) = coefficient n i :=
  MvPolynomial.eval₂Hom_X' _ _ _

end IsoComm.V23.Scalars
