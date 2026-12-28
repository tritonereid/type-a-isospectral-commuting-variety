import Proof.V23Pullback
import Proof.V19DepthY

/-! # Flatness over the ordered second coordinates, before and after normality -/

noncomputable section
namespace IsoComm.V23.Triples
open V19 MvPolynomial Points
open scoped Classical
set_option maxHeartbeats 190000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

local instance complexAlgebra (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance complexModule (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

local instance ynMod (n : ℕ) : Module (Y n) (Norm n) := Algebra.toModule

def second (n : ℕ) : Y n →ₐ[ℂ] glRing n :=
  MvPolynomial.aeval (eig2 (glCoordinates n))

scoped instance secondAlgebra (n : ℕ) : Algebra (Y n) (glRing n) :=
  (second n).toRingHom.toAlgebra

local instance ygMod (n : ℕ) : Module (Y n) (glRing n) := Algebra.toModule

lemma second_X (i : Fin n) : algebraMap (Y n) (glRing n) (X i) = eig2 (glCoordinates n) i :=
  MvPolynomial.aeval_X (eig2 (glCoordinates n)) i

lemma pull_second (n : ℕ) : (pull n).comp (second n) = bMap n := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,bMap_X]
  rw [second,aeval_X]
  exact pull_b i

def linearPull (n : ℕ) : glRing n →ₗ[Y n] Norm n where
  toFun := pull n
  map_add' := map_add _
  map_smul' r x := by
    change pull n (second n r * x) = bMap n r * pull n x
    rw [map_mul]
    exact congrArg (· * pull n x) (DFunLike.congr_fun (pull_second n) r)

end IsoComm.V23.Triples
