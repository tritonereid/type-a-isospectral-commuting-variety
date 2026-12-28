import Proof.V23DirectCriterion

/-!
# A first-quadrant total complex

The two differentials already include the signs. The term in degree n uses
only the pairs (i,j) with i+j=n. In this convention transposition requires
no further sign change.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open CategoryTheory
variable {R : Type} [CommRing R]
set_option maxHeartbeats 400000

structure Grid (R : Type) [CommRing R] where
  X : ℕ → ℕ → ModuleCat.{0} R
  h : ∀ i j, X i j →ₗ[R] X (i+1) j
  v : ∀ i j, X i j →ₗ[R] X i (j+1)
  hh : ∀ i j x, h (i+1) j (h i j x) = 0
  vv : ∀ i j x, v i (j+1) (v i j x) = 0
  hv : ∀ i j x, h i (j+1) (v i j x) + v (i+1) j (h i j x) = 0

namespace Grid
variable (B : Grid R)

abbrev Term (n : ℕ) := ∀ i j : ℕ, PLift (i+j=n) → B.X i j

def atTerm (n i j : ℕ) (e : i+j=n) : B.Term n →ₗ[R] B.X i j where
  toFun x := x i j ⟨e⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hor (n i j : ℕ) (e : i+j=n+1) : B.Term n →ₗ[R] B.X i j :=
  match i with
  | 0 => 0
  | i+1 => (B.h i j).comp (B.atTerm n i j (by omega))

def ver (n i j : ℕ) (e : i+j=n+1) : B.Term n →ₗ[R] B.X i j :=
  match j with
  | 0 => 0
  | j+1 => (B.v i j).comp (B.atTerm n i j (by omega))

def d (n : ℕ) : B.Term n →ₗ[R] B.Term (n+1) :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun e =>
    B.hor n i j e.down + B.ver n i j e.down

lemma d_top {n i : ℕ} (x : B.Term n) (e : PLift (i+1+0=n+1)) :
    B.d n x (i+1) 0 e = B.h i 0 (x i 0 ⟨by have := e.down; omega⟩) := add_zero _

lemma d_left {n j : ℕ} (x : B.Term n) (e : PLift (0+(j+1)=n+1)) :
    B.d n x 0 (j+1) e = B.v 0 j (x 0 j ⟨by have := e.down; omega⟩) := zero_add _

lemma d_mid {n i j : ℕ} (x : B.Term n) (e : PLift (i+1+(j+1)=n+1)) :
    B.d n x (i+1) (j+1) e = B.h i (j+1) (x i (j+1) ⟨by have := e.down; omega⟩) +
      B.v (i+1) j (x (i+1) j ⟨by have := e.down; omega⟩) := rfl

lemma square (n : ℕ) (x : B.Term n) : B.d (n+1) (B.d n x) = 0 := by
  funext i j e
  have := e.down
  change B.d (n+1) (B.d n x) i j e = 0
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero => omega
      | succ j => rw [d_left,d_left,vv]
  | succ i =>
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i => rw [d_top,d_top,hh]
    | succ j =>
      rw [d_mid]
      cases i <;> cases j <;> simp only [d_left,d_top,d_mid,map_add,hh,vv,zero_add,add_zero,hv]

def total : CochainComplex (ModuleCat.{0} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (B.Term n))
    (fun n => ModuleCat.ofHom (B.d n)) (fun n =>
      ModuleCat.hom_ext (LinearMap.ext (B.square n)))

lemma total_d (n : ℕ) : B.total.d n (n+1) = ModuleCat.ofHom (B.d n) := by
  dsimp only [total,CochainComplex.of]
  rw [CochainComplex.of_d]

def swap : Grid R where
  X i j := B.X j i
  h i j := B.v j i
  v i j := B.h j i
  hh i j := B.vv j i
  vv i j := B.hh j i
  hv i j x := (add_comm _ _).trans (B.hv j i x)

def swapEquiv (n : ℕ) : B.swap.Term n ≃ₗ[R] B.Term n where
  toFun x i j h := x j i ⟨(Nat.add_comm j i).trans h.down⟩
  invFun x i j h := x j i ⟨(Nat.add_comm j i).trans h.down⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def swapIso : B.swap.total ≅ B.total :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (B.swapEquiv n).toModuleIso) (by
    intro i j hij
    change i+1=j at hij
    subst j
    rw [total_d,total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : B.swap.Term i)
    change B.d i (B.swapEquiv i x) = B.swapEquiv (i+1) (B.swap.d i x)
    funext a b e
    have := e.down
    change B.d i (B.swapEquiv i x) a b e = B.swap.d i x b a ⟨by omega⟩
    cases a <;> cases b
    · omega
    · rw [d_left,d_top]; rfl
    · rw [d_top,d_left]; rfl
    · rw [d_mid,d_mid]; exact add_comm _ _)

variable {B} {C : Grid R}
structure Map (B C : Grid R) where
  app : ∀ i j, B.X i j →ₗ[R] C.X i j
  hor : ∀ i j x, C.h i j (app i j x) = app (i+1) j (B.h i j x)
  ver : ∀ i j x, C.v i j (app i j x) = app i (j+1) (B.v i j x)

namespace Map
variable (u : Map B C)

def component (n : ℕ) : B.Term n →ₗ[R] C.Term n :=
  LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.pi fun e =>
    (u.app i j).comp (B.atTerm n i j e.down)

lemma component_apply (n : ℕ) (x : B.Term n) (i j : ℕ) (e : PLift (i+j=n)) :
    u.component n x i j e = u.app i j (x i j e) := rfl

def totalMap : B.total ⟶ C.total where
  f n := ModuleCat.ofHom (u.component n)
  comm' i j hij := by
    change i+1=j at hij
    subst j
    rw [total_d,total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (x : B.Term i)
    change C.d i (u.component i x) = u.component (i+1) (B.d i x)
    funext a b e
    have := e.down
    cases a <;> cases b
    · omega
    · rw [d_left,component_apply,component_apply,d_left,u.ver]
    · rw [d_top,component_apply,component_apply,d_top,u.hor]
    · rw [d_mid,component_apply,component_apply,component_apply,d_mid,map_add,u.hor,u.ver]

def swap : Map B.swap C.swap where
  app i j := u.app j i
  hor i j := u.ver j i
  ver i j := u.hor j i

lemma swap_natural : CommSq u.swap.totalMap B.swapIso.hom C.swapIso.hom u.totalMap :=
  ⟨by ext n : 1; rfl⟩

end Map
end Grid
end IsoComm.V19.Cech.Direct
