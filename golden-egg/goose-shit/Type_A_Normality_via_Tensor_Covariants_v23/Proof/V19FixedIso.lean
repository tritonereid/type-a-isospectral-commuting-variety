import Proof.V19Fixed

/-!
# Invariants of the Čech transform

The isomorphism on fixed points is a chain isomorphism, and induces
an isomorphism on the fixed part of the cohomology of every localization.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Cech Coloring CategoryTheory
open scoped Classical

variable {n m : ℕ} {J : Finset (Fin n)}

lemma fixedD_fixedD (a : ℕ) (x : fixedTerm m J a) :
    fixedD m J (a+1) (fixedD m J a x) = 0 :=
  Subtype.ext ((twist m J).cube.d_d a x.val)

def fixedComplex (m : ℕ) (J : Finset (Fin n)) : CochainComplex (ModuleCat (R n m)) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of (R n m) (fixedTerm m J (a+1)))
    (fun a => ModuleCat.ofHom (fixedD m J (a+1))) (fun a => by
      rw [← ModuleCat.ofHom_comp,show fixedD m J (a+1+1) ∘ₗ fixedD m J (a+1) = 0
        from LinearMap.ext (fixedD_fixedD _)]
      rfl)

/-- Lemma 3.6(i), for any subset of the auxiliary ideal factors. -/
def invariantIso (m : ℕ) (J : Finset (Fin n)) : fixedComplex m J ≅ (plain m J).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (fixedEquiv m J (i+1)).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      dsimp only [fixedComplex,Cover.complex,CochainComplex.of]
      rw [CochainComplex.of_d,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => (lemma36_dual m J (i+1) x).symm)

end IsoComm.V19.Hilb
