import Proof.V19DepthDen

/-! # Flatness over both coordinate bases of every ordered chart -/

noncomputable section
namespace IsoComm.V19.Hilb
open MvPolynomial
variable {n m : ℕ} {S : Finset (Fin (count n m))}

def collectX (n m : ℕ) : BZ n m ≃ₐ[ℂ] MvPolynomial (Fin n) (B n m) :=
  (renameEquiv ℂ (Equiv.sumAssoc (Fin n) (Fin n) (Fin m))).trans
    (sumAlgEquiv ℂ (Fin n) (Fin n ⊕ Fin m))

def includeY (n m : ℕ) : B n m →ₐ[ℂ] BZ n m :=
  rename (Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr)

scoped instance byToBzAlgebra : Algebra (B n m) (BZ n m) :=
  (includeY n m).toRingHom.toAlgebra

lemma includeY_comp (p : B n m) :
    bzMap n m (includeY n m p) = byMap n m p := by
  have h : (bzMap n m).comp (includeY n m) = byMap n m := by
    apply MvPolynomial.algHom_ext
    rintro (i|k) <;> simp [includeY]
  exact DFunLike.congr_fun h p

lemma collectX_include (p : B n m) : collectX n m (includeY n m p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [collectX,includeY,sumAlgEquiv_C_inl]
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | mul_X _ i ha =>
    rw [map_mul,map_mul,map_mul,ha]
    cases i <;> simp [collectX,includeY,sumAlgEquiv_X_inr]

theorem flat_base (n m : ℕ) : Module.Flat (B n m) (BZ n m) := by
  apply Depth.flat_congr (RingEquiv.refl (B n m)) (collectX n m).toRingEquiv.toAddEquiv
  intro r x
  change collectX n m (includeY n m r * x) = r • collectX n m x
  rw [map_mul,collectX_include,Algebra.smul_def]
  rfl

scoped instance byTower : IsScalarTower (B n m) (BZ n m) (R n m) :=
  IsScalarTower.of_algebraMap_eq fun p => (includeY_comp p).symm

theorem flat_ordered_all (S : Finset (Fin (count n m))) :
    Module.Flat (B n m) (ordered n m S) := by
  have := flat_base n m
  have := flat_ordered_z_all S
  have ht : IsScalarTower (B n m) (BZ n m) (ordered n m S) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r x
    rw [← IsScalarTower.algebraMap_smul (R n m) (algebraMap (B n m) (BZ n m) r),
      ← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_smul]
  exact Module.Flat.trans _ (BZ n m) _

theorem flat_ordered (_hS : S.Nonempty) :
    Module.Flat (B n m) (ordered n m S) := flat_ordered_all S

end IsoComm.V19.Hilb
