import Proof.V19CxSquare

/-!
# Totalization in the category of modules and the two input actions
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable {R : Type} [CommRing R]

namespace Cube

open CategoryTheory

def complex (X : Cube R m) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of R (X.Term a)) (fun a => ModuleCat.ofHom (X.d a))
    (fun a => by
      rw [← ModuleCat.ofHom_comp,show X.d (a+1) ∘ₗ X.d a = 0 from LinearMap.ext (X.d_d a)]
      rfl)

structure Hom (X Y : Cube R m) where
  app : ∀ D, X.obj D →ₗ[R] Y.obj D
  natural : ∀ {D E} (h : D ⊆ E) (x : X.obj D), Y.map h (app D x) = app E (X.map h x)

namespace Hom

variable {X Y : Cube R m} (f : X.Hom Y)

def degree (a : ℕ) : X.Term a →ₗ[R] Y.Term a :=
  LinearMap.pi fun E => (f.app E.val).comp (LinearMap.proj E)

@[simp] lemma degree_apply (a : ℕ) (x : X.Term a) (E : Cell m a) :
    f.degree a x E = f.app E.val (x E) := rfl

lemma comm (a : ℕ) (x : X.Term a) : Y.d a (f.degree a x) = f.degree (a+1) (X.d a x) := by
  funext E
  simp only [degree_apply,d_apply,f.natural,map_sum,map_smul]

def map : X.complex ⟶ Y.complex where
  f a := ModuleCat.ofHom (f.degree a)
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    dsimp only [complex,CochainComplex.of]
    rw [CochainComplex.of_d,CochainComplex.of_d,← ModuleCat.ofHom_comp,← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom (LinearMap.ext (f.comm i))

end Hom

end Cube

def permute (n : ℕ) (τ : Orderings m) : (covCube n m).Hom (covCube n m) where
  app D := actS n D τ
  natural := fun h x => faceMap_actS h τ x

def multiply (H : TestPoly n m) : (covCube n m).Hom (covCube n m) where
  app D := actQ D H
  natural := fun h x => faceMap_actQ h H x

abbrev termS (n a : ℕ) (τ : Orderings m) : Module.End (TestPoly n m) (term n m a) :=
  (permute n τ).degree a

abbrev termQ (a : ℕ) (H : TestPoly n m) : Module.End (TestPoly n m) (term n m a) :=
  (multiply H).degree a

lemma termS_apply (a : ℕ) (τ : Orderings m) (x : term n m a) (D : Cell m a) :
    termS n a τ x D = actS n D.val τ (x D) := rfl

lemma termQ_apply (a : ℕ) (H : TestPoly n m) (x : term n m a) (D : Cell m a) :
    termQ a H x D = actQ D.val H (x D) := rfl

lemma termS_comm (a : ℕ) (τ : Orderings m) (x : term n m a) :
    (covCube n m).d a (termS n a τ x) = termS n (a+1) τ ((covCube n m).d a x) :=
  (permute n τ).comm a x

lemma termQ_comm (a : ℕ) (H : TestPoly n m) (x : term n m a) :
    (covCube n m).d a (termQ a H x) = termQ (a+1) H ((covCube n m).d a x) :=
  (multiply H).comm a x

end IsoComm.V19.Cx
