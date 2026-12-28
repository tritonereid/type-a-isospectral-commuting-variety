import Proof.V23GeometricEnd
import Proof.V19CovQuotPrime
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# The skew group ring acts faithfully and exhausts the opposite endomorphism ring

Single terms act on forms by precomposition with multiplication followed
on the input side by the prescribed permutation of ordered points. The
opposite endomorphism ring accounts for contravariance of dualization.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued IsoComm.V19.Hilb.Affine Cx Coloring External Smooth
open SkewMonoidAlgebra
attribute [local instance] Symmetric.actPoly
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

abbrev Skew (m : ℕ) := SkewMonoidAlgebra (R 0 m) (Orderings m)
abbrev RightEnd (m : ℕ) := (CategoryTheory.End (dualBundle 0 m))ᵐᵒᵖ

variable {m : ℕ} {S : Finset (Fin (count 0 m))}

def skewEnd (a : Skew m) : RightEnd m :=
  MulOpposite.op (CategoryTheory.End.of (tupleMap (fun σ => a.coeff σ)).descend)

lemma skewOp (a : Skew m) : globalOp (skewEnd a).unop.asHom = Curve.offer 0 m (fun σ => a.coeff σ) :=
  globalOp_tuple _

lemma rightEnd_ext {f g : RightEnd m}
    (h : ∀ S : Finset (Fin (count 0 m)), ∀ hS : S.Nonempty,
      ∀ x : Sec (baseMap S hS) (dualBundle 0 m), ∀ y : U S,
        dualChart hS (f.unop.asHom.app (baseMap S hS ''ᵁ ⊤) x) y =
        dualChart hS (g.unop.asHom.app (baseMap S hS ''ᵁ ⊤) x) y) : f = g := by
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  apply chartEnd_ext
  intro S hS
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [chartEnd_value,chartEnd_value]
  exact LinearMap.ext (h S hS x)

def operatorValue (hS : S.Nonempty) (a : Skew m) : Module.End (A S) (U S) :=
  value ⟨Curve.offer 0 m (fun σ => a.coeff σ),Curve.offer_mem _ hS⟩

lemma skewEnd_value (hS : S.Nonempty) (a : Skew m)
    (x : Sec (baseMap S hS) (dualBundle 0 m)) (y : U S) :
    dualChart hS ((skewEnd a).unop.asHom.app (baseMap S hS ''ᵁ ⊤) x) y =
      dualChart hS x (operatorValue hS a y) := by
  rw [← chartEnd_value]
  change chartEnd (tupleMap (fun σ => a.coeff σ)).descend hS _ _ = _
  rw [chartEnd_tuple,dualEnd_apply]
  rfl

lemma operatorValue_add (hS : S.Nonempty) (a b : Skew m) (y : U S) :
    operatorValue hS (a+b) y = operatorValue hS a y + operatorValue hS b y := by
  apply Subtype.ext
  let p := fun σ => a.coeff σ
  let q := fun σ => b.coeff σ
  change moment y.val (Curve.offer 0 m (fun σ => (a+b).coeff σ)) =
    moment y.val (Curve.offer 0 m p) + moment y.val (Curve.offer 0 m q)
  have h : (fun σ => (a+b).coeff σ) = p+q := by
    funext σ
    rw [coeff_add,add_apply]
    rfl
  rw [h,map_add,map_add]

lemma operatorValue_single (hS : S.Nonempty) (σ : Orderings m) (p : R 0 m) (y : U S) :
    (operatorValue hS (single σ p) y).val = embed 0 m p * Hilb.perm 0 σ y.val := by
  change (∑ τ, embed 0 m ((single σ p).coeff τ) * Hilb.perm 0 τ y.val) = _
  simp [Finsupp.single_apply,ite_mul,apply_ite (embed 0 m)]

lemma skewEnd_add (a b : Skew m) : skewEnd (a+b) = skewEnd a + skewEnd b := by
  apply rightEnd_ext
  intro S hS x y
  change _ = dualChart hS (((skewEnd a).unop.asHom.app (baseMap S hS ''ᵁ ⊤) x :
    Sec (baseMap S hS) (dualBundle 0 m)) +
    (skewEnd b).unop.asHom.app (baseMap S hS ''ᵁ ⊤) x) y
  rw [map_add,LinearMap.add_apply,
    skewEnd_value,skewEnd_value,skewEnd_value,operatorValue_add,map_add]

lemma skewEnd_mul_single (σ τ : Orderings m) (p q : R 0 m) :
    skewEnd (single σ p * single τ q) = skewEnd (single σ p) * skewEnd (single τ q) := by
  rw [single_mul_single]
  apply rightEnd_ext
  intro S hS x y
  change _ = dualChart hS (((skewEnd (single σ p)).unop.asHom ≫
    (skewEnd (single τ q)).unop.asHom).app _ x) y
  rw [Hom.comp_app,ConcreteCategory.comp_apply,skewEnd_value,skewEnd_value,skewEnd_value]
  apply congrArg (dualChart hS x)
  apply Subtype.ext
  rw [operatorValue_single,operatorValue_single,operatorValue_single,
    map_mul,map_mul,perm_embed,perm_mul,mul_assoc]
  rfl

lemma skewEnd_mul (a b : Skew m) : skewEnd (a*b) = skewEnd a * skewEnd b := by
  induction a using SkewMonoidAlgebra.induction_on' with
  | add a c ha hc => rw [add_mul,skewEnd_add,ha,hc,skewEnd_add,add_mul]
  | single σ p =>
    induction b using SkewMonoidAlgebra.induction_on' with
    | add b c hb hc => rw [mul_add,skewEnd_add,hb,hc,skewEnd_add,mul_add]
    | single τ q => exact skewEnd_mul_single σ τ p q

lemma skewEnd_one (m : ℕ) : skewEnd (1 : Skew m) = 1 := by
  apply rightEnd_ext
  intro S hS x y
  rw [skewEnd_value]
  change dualChart hS x (operatorValue hS (single 1 1) y) = dualChart hS x y
  apply congrArg (dualChart hS x)
  apply Subtype.ext
  rw [operatorValue_single,map_one,one_mul,perm_one]

def ρ (m : ℕ) : Skew m →+* RightEnd m where
  toFun := skewEnd
  map_add' := skewEnd_add
  map_mul' := skewEnd_mul
  map_one' := skewEnd_one m
  map_zero' := by
    have h := skewEnd_add (0 : Skew m) 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm

theorem ρ_bijective (m : ℕ) : Function.Bijective (ρ m) := by
  constructor
  · intro a b h
    apply coeff_injective
    ext σ : 1
    have he := (skewOp a).symm.trans ((congrArg (fun f : RightEnd m => globalOp f.unop.asHom) h).trans
      (skewOp b))
    exact embed_inj _ _ (congrFun he σ)
  · intro f
    choose p hp using globalOp_regular f.unop.asHom
    let a : Skew m := ofCoeff (Finsupp.equivFunOnFinite.symm p)
    refine ⟨a,?_⟩
    apply MulOpposite.unop_injective
    apply CategoryTheory.End.ext
    apply globalOp_injective 0 m
    exact (skewOp a).trans (funext hp)

theorem ρ_permutation (σ : Orderings m) :
    (ρ m (single σ 1)).unop.asHom = (dualPermutation 0 σ⁻¹).descend := by
  apply chartEnd_ext
  intro S hS
  change chartEnd (tupleMap (fun τ => (single σ (1:R 0 m)).coeff τ)).descend hS = _
  rw [chartEnd_tuple]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [chartEnd_value]
  have e : dualChart hS ((dualPermutation 0 σ⁻¹).descend.app (baseMap S hS ''ᵁ ⊤) x) =
      dualS S σ⁻¹ (dualChart hS x) := (dualPermutation 0 σ⁻¹).on_sections ⟨S,hS⟩ x
  rw [e,dualS,inv_inv]
  apply LinearMap.ext
  intro y
  change dualChart hS x (operatorValue hS (single σ 1) y) = dualChart hS x (permMap S σ y)
  apply congrArg (dualChart hS x)
  apply Subtype.ext
  rw [operatorValue_single,map_one,one_mul]
  rfl

theorem ρ_polynomial (p : R 0 m) :
    (ρ m (single 1 p)).unop.asHom = (dualPolynomial p).descend := by
  apply chartEnd_ext
  intro S hS
  change chartEnd (tupleMap (fun τ : Orderings m => (single 1 p).coeff τ)).descend hS = _
  rw [chartEnd_tuple]
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (dualChart hS).surjective x
  rw [chartEnd_value]
  have e : dualChart hS ((dualPolynomial p).descend.app (baseMap S hS ''ᵁ ⊤) x) =
      dualQ S p (dualChart hS x) := (dualPolynomial p).on_sections ⟨S,hS⟩ x
  rw [e]
  apply LinearMap.ext
  intro y
  change dualChart hS x (operatorValue hS (single 1 p) y) = dualChart hS x (multMap S p y)
  apply congrArg (dualChart hS x)
  apply Subtype.ext
  rw [operatorValue_single,perm_one]
  rfl

end IsoComm.V19.Hilb.Geometric
