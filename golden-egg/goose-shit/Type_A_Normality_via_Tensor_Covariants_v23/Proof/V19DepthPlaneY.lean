import Proof.V19Charts

/-! The two polynomial bases of the ordered Hilbert charts. -/
noncomputable section
namespace IsoComm.V19.Hilb
open MvPolynomial
variable {n m : ℕ}

abbrev B (n m : ℕ) := MvPolynomial (Fin n ⊕ Fin m) ℂ

abbrev BZ (n m : ℕ) := MvPolynomial ((Fin n ⊕ Fin n) ⊕ Fin m) ℂ

def byMap (n m : ℕ) : B n m →ₐ[ℂ] R n m := aeval (Sum.elim (zy m) (py n))

def bzMap (n m : ℕ) : BZ n m →ₐ[ℂ] R n m :=
  aeval (Sum.elim (Sum.elim (zx m) (zy m)) (py n))

scoped instance byAlgebra : Algebra (B n m) (R n m) :=
  (byMap n m).toRingHom.toAlgebra

scoped instance bzAlgebra : Algebra (BZ n m) (R n m) :=
  (bzMap n m).toRingHom.toAlgebra

@[simp] lemma byMap_z (i : Fin n) : byMap n m (X (.inl i)) = zy m i := aeval_X _ _
@[simp] lemma byMap_p (i : Fin m) : byMap n m (X (.inr i)) = py n i := aeval_X _ _

@[simp] lemma bzMap_zx (i : Fin n) : bzMap n m (X (.inl (.inl i))) = zx m i := aeval_X _ _
@[simp] lemma bzMap_zy (i : Fin n) : bzMap n m (X (.inl (.inr i))) = zy m i := aeval_X _ _
@[simp] lemma bzMap_p (i : Fin m) : bzMap n m (X (.inr i)) = py n i := aeval_X _ _

lemma byAlgebra_apply (b : B n m) : algebraMap (B n m) (R n m) b = byMap n m b := rfl
lemma bzAlgebra_apply (b : BZ n m) : algebraMap (BZ n m) (R n m) b = bzMap n m b := rfl

end IsoComm.V19.Hilb
