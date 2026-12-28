import Proof.V19CxActions

/-!
# Terms and differentials of the signed evaluation cube

A cell in degree d is a choice of the d output factors in degree one.
The degree differential uses the usual tensor-product sign on deletion
of an index from the target cell.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable {R : Type} [CommRing R]

structure Cube (R : Type) [CommRing R] (m : ℕ) where
  obj : Finset (Fin m) → Type
  [add : ∀ D, AddCommGroup (obj D)]
  [module : ∀ D, Module R (obj D)]
  map : ∀ {D E : Finset (Fin m)}, D ⊆ E → obj D →ₗ[R] obj E
  refl : ∀ {D} (x : obj D), map (Finset.Subset.refl D) x = x
  trans : ∀ {D E J} (h : D ⊆ E) (h' : E ⊆ J) (x : obj D),
    map h' (map h x) = map (Finset.Subset.trans h h') x

attribute [instance] Cube.add Cube.module

abbrev Cell (m d : ℕ) := {D : Finset (Fin m) // D.card = d}

def sign (R : Type) [CommRing R] (E : Finset (Fin m)) (k : Fin m) : R :=
  (-1 : R) ^ (E.filter (· < k)).card

lemma sign_square (R : Type) [CommRing R] (E : Finset (Fin m)) (k : Fin m) :
    sign R E k * sign R E k = 1 := by
  unfold sign
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

section
variable {d : ℕ}

def without (E : Cell m (d+1)) (k : ↥E.val) : Cell m d :=
  ⟨E.val.erase k.val, by rw [Finset.card_erase_of_mem k.property,E.property,Nat.add_sub_cancel]⟩

lemma without_subset (E : Cell m (d+1)) (k : ↥E.val) :
    (without E k).val ⊆ E.val := Finset.erase_subset _ _

end

namespace Cube

variable (X : Cube R m)

abbrev Term (d : ℕ) := (E : Cell m d) → X.obj E.val

def d (a : ℕ) : X.Term a →ₗ[R] X.Term (a+1) :=
  LinearMap.pi fun E => ∑ k : ↥E.val,
    sign R E.val k.val • ((X.map (without_subset E k)).comp (LinearMap.proj (without E k)))

lemma d_apply (a : ℕ) (x : X.Term a) (E : Cell m (a+1)) :
    X.d a x E =
      ∑ k : ↥E.val, sign R E.val k.val • X.map (without_subset E k) (x (without E k)) := by
  simp [d, LinearMap.sum_apply]

end Cube

def covCube (n m : ℕ) : Cube (TestPoly n m) m where
  obj := Face n
  map := fun h => faceMap n h
  refl := faceMap_self
  trans := faceMap_faceMap

abbrev term (n m d : ℕ) := (covCube n m).Term d

theorem finite_term (n m d : ℕ) : Module.Finite (TestPoly n m) (term n m d) := by
  change Module.Finite (TestPoly n m) ((E : Cell m d) → Face n E.val)
  infer_instance

end IsoComm.V19.Cx
