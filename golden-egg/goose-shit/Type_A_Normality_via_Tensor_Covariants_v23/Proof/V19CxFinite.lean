import Proof.V19CxSym
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Coherence of the terms and reduced structure on the polygraphs

We use the affine module criterion. Over the noetherian polynomial
ring each term is finite, finitely presented, and every module of
relations between finitely many sections is finitely generated.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

theorem graphIdeal_radical (n : ℕ) (D : Finset (Fin m)) : (graphIdeal n D).IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
  intro f hf c hc
  have h := mem_graphIdeal.mp hf c hc
  simpa using h

theorem polyFace_reduced (n : ℕ) (D : Finset (Fin m)) : IsReduced (PolyFace n D) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (graphIdeal_radical _ _)

theorem face_finitePresentation (n : ℕ) (D : Finset (Fin m)) :
    Module.FinitePresentation (TestPoly n m) (Face n D) :=
  Module.finitePresentation_of_finite _ _

theorem term_finitePresentation (n m a : ℕ) :
    Module.FinitePresentation (TestPoly n m) (term n m a) := by
  let := finite_term n m a
  exact Module.finitePresentation_of_finite _ _

theorem term_relations_fg {a d : ℕ}
    (f : (Fin d → TestPoly n m) →ₗ[TestPoly n m] term n m a) :
    (LinearMap.ker f).FG :=
  IsNoetherian.noetherian _

theorem term_coherent (n m a : ℕ) :
    Module.Finite (TestPoly n m) (term n m a) ∧
    Module.FinitePresentation (TestPoly n m) (term n m a) ∧
    ∀ d (f : (Fin d → TestPoly n m) →ₗ[TestPoly n m] term n m a),
      (LinearMap.ker f).FG :=
  ⟨finite_term n m a,term_finitePresentation n m a,fun _ => term_relations_fg⟩

end IsoComm.V19.Cx
