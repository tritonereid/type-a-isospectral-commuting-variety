import Proof.V23Rank

/-! # The kernel calculation as an isomorphism on degree-zero cohomology -/

noncomputable section
namespace IsoComm.V23.Symmetric
open V19 V19.Hilb V19.Hilb.Incidence V19.Cx V19.Hyper
open CategoryTheory DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard RingHomInvPair.of_ringEquiv
variable {n m : ℕ}

def kernelIso (n m : ℕ) :
    Ker (P n m) ≃ₗ[R n m] Ker (G n m) where
  toFun x := comparison36H0 n m x
  invFun x := (comparison36H0 n m).symm x
  left_inv x := (comparison36H0 n m).symm_apply_apply x
  right_inv x := (comparison36H0 n m).apply_symm_apply x
  map_add' x y := (comparison36H0 n m).map_add x y
  map_smul' r x := (comparison36H0 n m).map_smul' r x

def degreeZero (n m : ℕ) : H (P n m) 0 ≅ H (G n m) 0 :=
  atZero (K := P n m) (L := G n m) (kernelIso n m)

def initial (p : unionIdeal n m) : H (P n m) 0 :=
  (zeroIso (P n m)).inv (polyH0 n m p)

def read (y : H (G n m) 0) (E : Cell (count m n) 1) : K m n :=
  let x : Ker (plainSwap n m) := (zeroIso (G n m)).hom y
  (x.val E : (plain n (Finset.univ : Finset (Fin m))).part E.val).val

lemma read_value (p : unionIdeal n m) (E : Cell (count m n) 1) :
    read ((degreeZero n m).hom (initial p)) E = embed m n (exchange n m p.val) := by
  have h : (zeroIso (G n m)).hom ((degreeZero n m).hom (initial p)) =
      kernelIso n m (polyH0 n m p) := by
    rw [degreeZero,atZero_apply,initial]
    exact congrArg (kernelIso n m) ((zeroIso (P n m)).toLinearEquiv.apply_symm_apply _)
  unfold read
  rw [h]
  exact comparison36H0_apply p E

end IsoComm.V23.Symmetric
