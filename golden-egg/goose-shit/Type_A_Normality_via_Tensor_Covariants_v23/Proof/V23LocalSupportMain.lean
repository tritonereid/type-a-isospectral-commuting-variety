import Proof.V23LocalSupportDerived
import Proof.V23DerivedDepth

/-! # Local cohomology sheaves on the strata of Definition 4.4

Comparison with mathlib's local cohomology over each local ring, followed by
the regular sequence characterization and both bounds on the first page of
(9). All sheaves here live on the original scheme: at a point of a locally
closed stratum the inverse image to that stratum has the same stalk.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper V19.Cx V19.Hilb V19.Stratum
open scoped IsoComm.V23.Affine Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

section Affine
variable {A : CommRingCat.{0}} [IsNoetherianRing A] (J : Ideal A) (p : PrimeSpectrum A)
  (M : ModuleCat.{0} A) (d : ℕ)

/-- The derived functor of the sheaf kernel, evaluated at a stalk. -/
abbrev sheafLocalH :=
  (point p).obj (((supported (apart J)).rightDerived d).obj (tilde M))

/-- The localization comparison uses an isomorphism of modules over the
local ring. -/
def stalkComparison :
    sheafLocalH J p M d ≅
      ((torsion (atIdeal J p)).rightDerived d).obj (loc p.asIdeal M) :=
  (localSupportStalk J p M d).some ≪≫
    ((torsion (atIdeal J p)).rightDerived d).mapIso (Affine.localized p M).toModuleIso.symm

def mathlibComparison :
    sheafLocalH J p M d ≅ (localCohomology (atIdeal J p) d).obj (loc p.asIdeal M) :=
  stalkComparison J p M d ≪≫ (moduleVsDerived _ _ d).symm

end Affine

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

abbrev sheafSupportedAt (F : Type) [AddCommGroup F] [Module (R n m) F] (x : s.locus) (d : ℕ) :=
  sheafLocalH (A := Sheaves.ring n m) s.diagonal x.val (ModuleCat.of _ F) d

omit [DecidableEq α] in
/-- Remark 4.6, stated using the stalks of the actual right derived
functors in the category of sheaves of modules. -/
theorem remark46_sheaf (F : Type) [AddCommGroup F] [Module (R n m) F]
    [Module.Finite (R n m) F] (c : ℤ) :
    (c.toNat : ℕ∞) ≤ stratumDepth s F ↔
      ∀ d : ℕ, (d : ℤ) < c → ∀ x : s.locus, IsZero (sheafSupportedAt s F x d) := by
  rw [remark46 s F c]
  have e (d : ℕ) (x : s.locus) := stalkComparison
    (A := Sheaves.ring n m) s.diagonal x.val (ModuleCat.of _ F) d
  exact ⟨fun h d hd x => IsZero.of_iso (h d hd x) (e d x),
    fun h d hd x => IsZero.of_iso (h d hd x) (e d x).symm⟩

/-- Lemma 4.11 applied to the first page of (9) in sheaf cohomology. -/
theorem page9_sheaf (d : ℕ) :
    (∀ b : ℕ, (b : ℤ) < (s.rank : ℤ) - d → ∀ x : s.locus,
      IsZero (sheafSupportedAt s (term n m d) x b)) ∧
    (Function.Injective s.z →
      ∀ b : ℕ, (b : ℤ) < 2 * ((s.rank : ℤ) - d) → ∀ x : s.locus,
        IsZero (sheafSupportedAt s (term n m d) x b)) := by
  have : Module.Finite (R n m) (term n m d) := finite_term n m d
  refine ⟨(remark46_sheaf s _ _).mp ?_,fun h => (remark46_sheaf s _ _).mp ?_⟩
  · rw [show ((s.rank : ℤ) - d).toNat = s.rank - d by omega]
    exact (lemma411_sequences s d).1
  · rw [show (2 * ((s.rank : ℤ) - d)).toNat = 2 * (s.rank - d) by omega]
    exact (lemma411_sequences s d).2 h

end IsoComm.V23.Support
