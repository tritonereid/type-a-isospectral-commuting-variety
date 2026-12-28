import Proof.V19CovGenerate
import Proof.V19CovPoly
import Mathlib.RingTheory.Support

/-!
# Finiteness and exact support

The output action of the polynomial ring factors through the reduced
polygraph ring. The identity matching detects every nonzero class, so the
annihilator is exactly the ideal of this union of graphs.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial
variable {n m : ℕ}

lemma pAct_mem (H : TestPoly n m) {F : Entries n m} (hF : F ∈ cov n m) :
    pAct H F ∈ cov n m := generated.pAct_mem (cov_generated n m) H hF

lemma qAct_mem (H : TestPoly n m) {F : Entries n m} (hF : F ∈ cov n m) :
    qAct H F ∈ cov n m := generated.qAct_mem (cov_generated n m) H hF

lemma permAct_mem (σ : Perm (Fin m)) {F : Entries n m} (hF : F ∈ cov n m) :
    permAct σ F ∈ cov n m := generated.permAct_mem (cov_generated n m) σ hF

namespace Polygraph

scoped instance outputModule (n m : ℕ) : Module (TestPoly n m) (cov n m) where
  smul H F := ⟨pAct H F.val,pAct_mem H F.property⟩
  mul_smul H K F := Subtype.ext <| funext fun r => funext fun s =>
    show pull r (H*K) * F.val r s = pull r H * (pull r K * F.val r s)
      from by rw [map_mul,mul_assoc]
  one_smul F := Subtype.ext <| funext fun r => funext fun s =>
    show pull r 1 * F.val r s = F.val r s from by rw [map_one,one_mul]
  smul_zero H := Subtype.ext <| funext fun r => funext fun _ => mul_zero (pull r H)
  smul_add H F G := Subtype.ext (pAct_add H F.val G.val)
  add_smul H K F := Subtype.ext <| funext fun r => funext fun s =>
    show pull r (H+K) * F.val r s = pull r H * F.val r s + pull r K * F.val r s
      from by rw [map_add,add_mul]
  zero_smul F := Subtype.ext <| funext fun r => funext fun s =>
    show pull r 0 * F.val r s = 0 from by rw [map_zero,zero_mul]

scoped instance outputSMul (n m : ℕ) : SMul (TestPoly n m) (cov n m) :=
  (outputModule n m).toSMul

lemma output_smul (H : TestPoly n m) (F : cov n m) (r s : Word n m) :
    (H • F).val r s = pull r H * F.val r s := rfl

lemma eigen_smul (P : Coeff n) (F : cov n m) :
    (rename Sum.inl P : TestPoly n m) • F = P • F := by
  apply Subtype.ext
  funext r s
  rw [output_smul,pull_base]
  rfl

instance finite_output (n m : ℕ) : Module.Finite (TestPoly n m) (cov n m) := by
  let : Algebra (Coeff n) (TestPoly n m) :=
    (rename (Sum.inl : Fin n ⊕ Fin n → Ambient n m) (R := ℂ)).toRingHom.toAlgebra
  have : IsScalarTower (Coeff n) (TestPoly n m) (cov n m) := by
    constructor
    intro P H F
    apply Subtype.ext
    funext r s
    change pull r (rename Sum.inl P * H) * F.val r s =
      P * (pull r H * F.val r s)
    rw [map_mul,pull_base,mul_assoc]
  exact Module.Finite.of_restrictScalars_finite (Coeff n) _ _

lemma annihilator (n m : ℕ) :
    Module.annihilator (TestPoly n m) (cov n m) = ideal n m := by
  ext H
  rw [Module.mem_annihilator,mem_ideal]
  constructor
  · intro h r
    let E : cov n m := ⟨graph 1 1,graph_mem _ _⟩
    have he := congrArg (fun F : cov n m => F.val r r) (h E)
    change pull r H * graph 1 1 r r = 0 at he
    simpa [graph] using he
  · intro h F
    apply Subtype.ext
    funext r s
    rw [output_smul,h,zero_mul]
    rfl

theorem support (n m : ℕ) :
    Module.support (TestPoly n m) (cov n m) = PrimeSpectrum.zeroLocus (ideal n m) := by
  rw [Module.support_eq_zeroLocus,annihilator]

end Polygraph
end IsoComm.V19
