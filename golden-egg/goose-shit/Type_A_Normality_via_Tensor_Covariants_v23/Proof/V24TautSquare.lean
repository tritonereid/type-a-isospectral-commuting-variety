import Proof.V24TautBicomplex
import Proof.V19CxMaps

/-!
# A signed incidence cube over a Čech cover

Rows use the marked resolution, including the empty face. Columns
use the Čech differential with the empty intersection omitted.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx
open scoped Classical

structure Square (A : Type) [CommRing A] (m t : ℕ) where
  rows : Finset (Fin t) → Cube A m
  pass : ∀ {S T}, S ⊆ T → (rows S).Hom (rows T)
  refl : ∀ {S D} (x : (rows S).obj D), (pass (Finset.Subset.refl S)).app D x = x
  trans : ∀ {S T W D} (h : S ⊆ T) (g : T ⊆ W) (x : (rows S).obj D),
    (pass g).app D ((pass h).app D x) = (pass (Finset.Subset.trans h g)).app D x

namespace Square
variable {A : Type} [CommRing A] {m t : ℕ} (X : Square A m t)

abbrev cols (D : Finset (Fin m)) : Cube A t where
  obj S := (X.rows S).obj D
  map h := (X.pass h).app D
  refl := X.refl
  trans h g := X.trans h g

abbrev block (i j : ℕ) := ∀ S : Cell t (j+1), (X.rows S.val).Term i

def h (i j : ℕ) : X.block i j →ₗ[A] X.block (i+1) j :=
  LinearMap.pi fun S => ((X.rows S.val).d i).comp (LinearMap.proj S)

def w (i j : ℕ) : X.block i j →ₗ[A] X.block i (j+1) :=
  LinearMap.pi fun S => ∑ k : ↥S.val, sign A S.val k.val •
    (((X.pass (without_subset S k)).degree i).comp (LinearMap.proj (without S k)))

lemma h_row (i j : ℕ) (x : X.block i j) (S : Cell t (j+1)) :
    X.h i j x S = (X.rows S.val).d i (x S) := rfl

lemma w_row (i j : ℕ) (x : X.block i j) (S : Cell t (j+2)) :
    X.w i j x S = ∑ k : ↥S.val, sign A S.val k.val •
      (X.pass (without_subset S k)).degree i (x (without S k)) := by
  simp [w,LinearMap.sum_apply]

lemma w_col (i j : ℕ) (x : X.block i j) (D : Cell m i) (S : Cell t (j+2)) :
    X.w i j x S D = (X.cols D.val).d (j+1) (fun E => x E D) S := by
  rw [w_row,Cube.d_apply,Finset.sum_apply]
  rfl

lemma ww (i j : ℕ) (x : X.block i j) : X.w i (j+1) (X.w i j x) = 0 := by
  funext S D
  rw [w_col]
  simp only [w_col]
  exact congrFun ((X.cols D.val).d_d (j+1) (fun E => x E D)) S

lemma hw (i j : ℕ) (x : X.block i j) :
    X.h i (j+1) (X.w i j x) = X.w (i+1) j (X.h i j x) := by
  funext S
  simp only [h_row,w_row,map_sum,map_smul,Cube.Hom.comm]

def grid : Bicomplex.Table A where
  obj i j := ModuleCat.of A (X.block i j)
  h i j := X.h i j
  v i j := (-1 : A) ^ i • X.w i j
  hh i j x := by
    funext S
    exact (X.rows S.val).d_d i (x S)
  vv i j x := by
    simp only [LinearMap.smul_apply,map_smul,ww,smul_zero]
  hv i j x := by
    simp only [LinearMap.smul_apply,map_smul,hw,pow_succ,mul_neg,mul_one,
      neg_smul,add_neg_cancel]

lemma v_col (i j : ℕ) (x : X.block i j) (D : Cell m i) (S : Cell t (j+2)) :
    (show X.block i (j+1) from X.grid.v i j x) S D =
      (-1 : A) ^ i • (X.cols D.val).d (j+1) (fun E => x E D) S :=
  congrArg ((-1 : A) ^ i • ·) (X.w_col i j x D S)

end Square
end IsoComm.V23.Taut
