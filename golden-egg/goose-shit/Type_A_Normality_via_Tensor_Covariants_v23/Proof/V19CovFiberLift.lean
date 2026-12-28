import Proof.V19CovFiberBase
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Rational and tensor extensions of vector fields

We take the second coefficient of a homomorphism into dual numbers.
Localization applies because the first component of a nonzero
denominator is invertible.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped nonZeroDivisors TensorProduct
open TrivSqZeroExt
variable {F A L : Type*} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
variable [Field L] [Algebra A L] [IsFractionRing A L]

def jet (L : Type*) [Field L] [Algebra A L] (D : Derivation F A A) :
    A →+* TrivSqZeroExt L L where
  toFun a := ⟨algebraMap A L a, algebraMap A L (D a)⟩
  map_one' := TrivSqZeroExt.ext (map_one _) (by
    change algebraMap A L (D 1) = 0
    rw [D.map_one_eq_zero,map_zero])
  map_mul' a b := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change algebraMap A L (D (a*b)) = algebraMap A L a * algebraMap A L (D b) +
      algebraMap A L (D a) * algebraMap A L b
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm _ (algebraMap A L b)])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by
    change algebraMap A L (D 0) = 0
    rw [map_zero,map_zero])
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (by
    change algebraMap A L (D (a+b)) = algebraMap A L (D a) + algebraMap A L (D b)
    rw [map_add,map_add])

lemma jet_unit (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L] (D : Derivation F A A)
    (x : A⁰) : IsUnit (jet L D x) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,isUnit_iff_ne_zero]
  exact mt IsFractionRing.to_map_eq_zero_iff.mp (nonZeroDivisors.ne_zero x.property)

def jetFrac (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]
    (D : Derivation F A A) : L →+* TrivSqZeroExt L L := IsLocalization.lift (jet_unit L D)

lemma jetFrac_algebra (D : Derivation F A A) (a : A) :
    jetFrac L D (algebraMap A L a) = jet L D a := IsLocalization.lift_eq (jet_unit L D) _

lemma fst_jetFrac (D : Derivation F A A) (x : L) : (jetFrac L D x).fst = x := by
  have h : (fstHom L L L).toRingHom.comp (jetFrac L D) = RingHom.id L := by
    apply IsLocalization.ringHom_ext A⁰
    ext a
    change (jetFrac L D (algebraMap A L a)).fst = _
    rw [jetFrac_algebra]
    rfl
  exact DFunLike.congr_fun h x

lemma snd_jetFrac_mul (D : Derivation F A A) (x y : L) :
    (jetFrac L D (x*y)).snd = x • (jetFrac L D y).snd + y • (jetFrac L D x).snd := by
  rw [map_mul,snd_mul,fst_jetFrac,fst_jetFrac,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op,smul_eq_mul,smul_eq_mul,mul_comm _ y]

def fracDer (L : Type*) [Field L] [Algebra F L] [Algebra A L]
    [IsScalarTower F A L] [IsFractionRing A L] (D : Derivation F A A) :
    Derivation F L L :=
  Derivation.mk' {
    toFun := fun x => (jetFrac L D x).snd
    map_add' := fun a b => by rw [map_add,snd_add]
    map_smul' := fun c x => by
      change (jetFrac L D (c • x)).snd = c • (jetFrac L D x).snd
      rw [Algebra.smul_def,snd_jetFrac_mul,IsScalarTower.algebraMap_apply F A L,
        jetFrac_algebra]
      change _ + x • algebraMap A L (D (algebraMap F A c)) = _
      rw [D.map_algebraMap,map_zero,smul_zero,add_zero,← IsScalarTower.algebraMap_apply,
        smul_eq_mul,Algebra.smul_def]
  } (snd_jetFrac_mul D)

lemma fracDer_algebra [Algebra F L] [IsScalarTower F A L] (D : Derivation F A A) (a : A) :
    fracDer L D (algebraMap A L a) = algebraMap A L (D a) :=
  congrArg TrivSqZeroExt.snd (jetFrac_algebra D a)

omit [IsDomain A] in
lemma tensor_leibniz (k : Type*) [Field k] [Algebra F k] (D : Derivation F A A)
    (x y : k ⊗[F] A) : D.toLinearMap.baseChange k (x * y) =
      x • D.toLinearMap.baseChange k y + y • D.toLinearMap.baseChange k x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    rw [add_mul,map_add,h₁,h₂,add_smul,map_add,smul_add,add_add_add_comm]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      rw [mul_add,map_add,h₁,h₂,add_smul,map_add,smul_add,add_add_add_comm]
    | tmul b y =>
      simp only [smul_eq_mul,Algebra.TensorProduct.tmul_mul_tmul,LinearMap.baseChange_tmul]
      change (a*b) ⊗ₜ[F] D (x*y) = (a*b) ⊗ₜ[F] (x * D y) + (b*a) ⊗ₜ[F] (y * D x)
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,TensorProduct.tmul_add,mul_comm b]

def tensorDer (k : Type*) [Field k] [Algebra F k] (D : Derivation F A A) :
    Derivation k (k ⊗[F] A) (k ⊗[F] A) :=
  Derivation.mk' (D.toLinearMap.baseChange k) (tensor_leibniz k D)

omit [IsDomain A] in
lemma tensorDer_tmul {k : Type*} [Field k] [Algebra F k] (D : Derivation F A A)
    (c : k) (a : A) : tensorDer k D (c ⊗ₜ[F] a) = c ⊗ₜ[F] D a :=
  LinearMap.baseChange_tmul D.toLinearMap _ _

end IsoComm.V19.Hilb.Fiber
