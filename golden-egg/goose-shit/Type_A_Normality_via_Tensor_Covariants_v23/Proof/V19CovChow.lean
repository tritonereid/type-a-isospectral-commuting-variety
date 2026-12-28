import Proof.V19CovSmoothBase
import Proof.V19CovNilpotent

/-!
# The affine symmetric product and the Hilbert–Chow map

The quotient ring consists exactly of functions invariant under permutations
of the ordered points. The spectator coordinates are untouched. Multiplication
gives the chart homomorphism out of the fibred tensor product.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open Cx Coloring Smooth
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
variable {n m : ℕ} {S : Finset (Fin (count n m))}

def inv (n m : ℕ) : Subring (R n m) where
  carrier := {p | ∀ σ : Orderings m, qPoly σ p = p}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' hp hq σ := by rw [map_add,hp σ,hq σ]
  mul_mem' hp hq σ := by rw [map_mul,hp σ,hq σ]
  neg_mem' hp σ := by rw [map_neg,hp σ]

abbrev B (n m : ℕ) := ↥(inv n m)

def chow (S : Finset (Fin (count n m))) : B n m →+* A S :=
  ((embed n m).comp (inv n m).subtype).codRestrict _ fun a =>
    ⟨poly_mem S a.val,fun σ => by
      change perm n σ (embed n m a.val) = embed n m a.val
      rw [perm_embed,a.property σ]⟩

scoped instance toBase (S : Finset (Fin (count n m))) : Algebra (B n m) (A S) :=
  (chow S).toAlgebra

scoped instance toOrdered (S : Finset (Fin (count n m))) : Algebra (B n m) (U S) :=
  ((inc S).comp (inv n m).subtype).toAlgebra

scoped instance viaBase (S : Finset (Fin (count n m))) : IsScalarTower (B n m) (A S) (U S) :=
  .of_algebraMap_eq fun _ => rfl

scoped instance viaPoints (S : Finset (Fin (count n m))) : IsScalarTower (B n m) (R n m) (U S) :=
  .of_algebraMap_eq fun _ => rfl

abbrev D (S : Finset (Fin (count n m))) := A S ⊗[B n m] R n m

def mult (S : Finset (Fin (count n m))) : D S →ₐ[A S] U S :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom (B n m) (R n m) _)
    (fun _ _ => Commute.all _ _)

lemma mult_tmul (a : A S) (p : R n m) :
    mult S (a ⊗ₜ[B n m] p) = a • onChart S p := rfl

lemma mult_surjective (hS : S.Nonempty) : Function.Surjective (mult S) := by
  intro x
  refine ⟨∑ t, Procesi.dual hS t x ⊗ₜ[B n m] Procesi.generator n m t,?_⟩
  simp only [map_sum,mult_tmul]
  exact Procesi.expand hS x

def transport (n : ℕ) (σ : Orderings m) : R n m →ₐ[B n m] R n m where
  __ := (qPoly σ).toRingHom
  commutes' p := p.property σ

def actD (S : Finset (Fin (count n m))) (σ : Orderings m) : D S →+* D S :=
  (Algebra.TensorProduct.map (AlgHom.id (A S) (A S)) (transport n σ)).toRingHom

lemma actD_tmul (σ : Orderings m) (a : A S) (p : R n m) :
    actD S σ (a ⊗ₜ[B n m] p) = a ⊗ₜ[B n m] qPoly σ p := rfl

lemma actD_one (x : D S) : actD S 1 x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rw [actD_tmul,q_id]
  | add x y hx hy => rw [map_add,hx,hy]

lemma actD_mul (g h : Orderings m) (x : D S) :
    actD S (g*h) x = actD S g (actD S h x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rw [actD_tmul,actD_tmul,actD_tmul,qPoly_mul]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma mult_actD (g : Orderings m) (x : D S) :
    mult S (actD S g x) = act g S (mult S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    rw [actD_tmul,mult_tmul,mult_tmul]
    apply Subtype.ext
    change a.val * embed n m (qPoly g p) = perm n g (a.val * embed n m p)
    rw [map_mul,a.property.2 g,perm_embed]
  | add x y hx hy => simp only [map_add,hx,hy]

end IsoComm.V19.Hilb.Symmetric
