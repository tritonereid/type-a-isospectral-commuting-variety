import Proof.V23KoszulTerms
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Difference of coordinate operators on dual tensor coefficients -/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct

variable (D : Type) [CommRing D] (P Q : Type)
  [CommRing P] [Algebra D P] [CommRing Q] [Algebra D Q]

/-- The dual tensor coefficients. Keeping the carrier bundled here gives
a single module instance throughout the exterior and tensor constructions. -/
def Coeff := Module.Dual D P ⊗[D] Q

instance coeffAddGroup : AddCommGroup (Coeff D P Q) :=
  inferInstanceAs (AddCommGroup (Module.Dual D P ⊗[D] Q))

instance coeffModule : Module D (Coeff D P Q) :=
  inferInstanceAs (Module D (Module.Dual D P ⊗[D] Q))

instance coeffFinite [Module.Finite D P] [Module.Projective D P] [Module.Finite D Q] :
    Module.Finite D (Coeff D P Q) :=
  inferInstanceAs (Module.Finite D (Module.Dual D P ⊗[D] Q))

instance coeffProjective [Module.Finite D P] [Module.Projective D P] [Module.Projective D Q] :
    Module.Projective D (Coeff D P Q) :=
  inferInstanceAs (Module.Projective D (Module.Dual D P ⊗[D] Q))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

lemma coeff_ext {N : Type} [AddCommGroup N] [Module D N]
    {u v : Coeff D P Q →ₗ[D] N}
    (h : ∀ (l : Module.Dual D P) (q : Q), u (l ⊗ₜ[D] q) = v (l ⊗ₜ[D] q)) :
    u = v :=
  TensorProduct.ext' h

/-- Left multiplication on the dual factor. -/
def left : P →ₐ[D] Module.End D (Coeff D P Q) where
  toFun x := TensorProduct.map (Algebra.lmul D P x).dualMap LinearMap.id
  map_zero' := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change ((Algebra.lmul D P 0).dualMap l) ⊗ₜ[D] q = 0
    rw [show (Algebra.lmul D P 0).dualMap l = 0 by
      ext p
      change l (0 * p) = 0
      rw [zero_mul,map_zero],TensorProduct.zero_tmul]
  map_one' := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change ((Algebra.lmul D P 1).dualMap l) ⊗ₜ[D] q = l ⊗ₜ[D] q
    rw [show (Algebra.lmul D P 1).dualMap l = l by
      ext p
      change l (1 * p) = l p
      rw [one_mul]]
  map_add' x y := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change ((Algebra.lmul D P (x+y)).dualMap l) ⊗ₜ[D] q =
      ((Algebra.lmul D P x).dualMap l) ⊗ₜ[D] q + ((Algebra.lmul D P y).dualMap l) ⊗ₜ[D] q
    rw [← TensorProduct.add_tmul]
    congr 1
    ext p
    change l ((x+y) * p) = l (x*p) + l (y*p)
    rw [add_mul,map_add]
  map_mul' x y := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change ((Algebra.lmul D P (x*y)).dualMap l) ⊗ₜ[D] q =
      ((Algebra.lmul D P x).dualMap ((Algebra.lmul D P y).dualMap l)) ⊗ₜ[D] q
    congr 1
    ext p
    change l (x * y * p) = l (y * (x * p))
    rw [mul_comm x y,mul_assoc]
  commutes' a := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change ((Algebra.lmul D P (algebraMap D P a)).dualMap l) ⊗ₜ[D] q = a • (l ⊗ₜ[D] q)
    rw [TensorProduct.smul_tmul']
    congr 1
    ext p
    change l (algebraMap D P a * p) = a • l p
    rw [← Algebra.smul_def,map_smul]

/-- Right multiplication on the undualized factor. -/
def right : Q →ₐ[D] Module.End D (Coeff D P Q) where
  toFun y := TensorProduct.map LinearMap.id (Algebra.lmul D Q y)
  map_zero' := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change l ⊗ₜ[D] (0 * q) = 0
    rw [zero_mul,TensorProduct.tmul_zero]
  map_one' := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change l ⊗ₜ[D] (1 * q) = l ⊗ₜ[D] q
    rw [one_mul]
  map_add' x y := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change l ⊗ₜ[D] ((x+y) * q) = l ⊗ₜ[D] (x * q) + l ⊗ₜ[D] (y * q)
    rw [add_mul, TensorProduct.tmul_add]
  map_mul' x y := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change l ⊗ₜ[D] (x * y * q) = l ⊗ₜ[D] (x * (y * q))
    rw [mul_assoc]
  commutes' a := by
    refine coeff_ext D P Q (N := Coeff D P Q) ?_
    intro l q
    change l ⊗ₜ[D] (algebraMap D Q a * q) = a • (l ⊗ₜ[D] q)
    rw [← Algebra.smul_def,TensorProduct.tmul_smul]

variable {P Q}

lemma left_tmul (x : P) (l : Module.Dual D P) (q : Q) :
    left D P Q x (l ⊗ₜ[D] q) = (l.comp (Algebra.lmul D P x)) ⊗ₜ[D] q := rfl

lemma right_tmul (y : Q) (l : Module.Dual D P) (q : Q) :
    right D P Q y (l ⊗ₜ[D] q) = l ⊗ₜ[D] (y * q) := rfl

lemma commute_lr (x : P) (y : Q) : Commute (left D P Q x) (right D P Q y) := by
  show left D P Q x * right D P Q y = right D P Q y * left D P Q x
  refine coeff_ext D P Q (N := Coeff D P Q) ?_
  intro l q
  rfl

variable {k ι : Type} [CommRing k] [Algebra k P] [Algebra k Q]
  (X : MvPolynomial ι k →ₐ[k] P) (Y : MvPolynomial ι k →ₐ[k] Q)

def delta (i : ι) : Module.End D (Coeff D P Q) :=
  left D P Q (X (MvPolynomial.X i)) - right D P Q (Y (MvPolynomial.X i))

lemma commute_left (x : P) (i : ι) : Commute (left D P Q x) (delta D X Y i) :=
  ((Commute.all x _).map _).sub_right (commute_lr _ _ _)

lemma commute_right (y : Q) (i : ι) : Commute (right D P Q y) (delta D X Y i) :=
  (commute_lr D _ y).symm.sub_right ((Commute.all y _).map _)

lemma delta_commute (i j : ι) : Commute (delta D X Y i) (delta D X Y j) :=
  (commute_left _ _ _ _ _).sub_left (commute_right _ _ _ _ _)

end IsoComm.V23.Koszul
