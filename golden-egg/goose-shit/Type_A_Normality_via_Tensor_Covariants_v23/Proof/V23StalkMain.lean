import Proof.V23Germs
import Proof.V23SheafMain
import Proof.V23Strata

/-! # Vanishing on actual cohomology sheaf stalks -/

noncomputable section
namespace IsoComm.V23.Sheaves
open V19 V19.Hyper V19.Cx V19.Hilb V19.Hilb.External V19.Hilb.Compare
open AlgebraicGeometry CategoryTheory DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
variable {n m : ℕ} (p : PrimeSpectrum (R n m))

theorem fixed_transfer (K : Hyper.Complex (R n m)) (u : Orderings m → (K ⟶ K)) (a : ℕ)
    (h : Subsingleton (fixedStalk K u p a)) :
    Subsingleton (Affine.fixedGerms (R := ring n m) p a K u) :=
  by
    have hs : ∀ x y : StalkH K p a, (∀ i, stalkAction p a (u i) x = x) →
        (∀ i, stalkAction p a (u i) y = y) → x = y := by
      intro x y hx hy
      exact congrArg (fun z : fixedStalk K u p a => z.val) (h.elim ⟨x,hx⟩ ⟨y,hy⟩)
    exact Affine.subsingleton_fixed (R := ring n m) (K := K) p a u hs

/-- Lemma 4.7. We use the actual stalk of the sheaf on the affine
scheme. No mixed-incidence hypothesis is needed for these bounds. -/
theorem lemma47 (hr : 2 ≤ (PrimeStratum p.asIdeal).rank) :
    (∀ a, (PrimeStratum p.asIdeal).rank ≤ a →
      Subsingleton ↥(Affine.germH (R := ring n m) p a (model5 n m).complex)) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (Affine.fixedGerms (R := ring n m) p a (model5 n m).complex
        (fun τ : Orderings m => (model5 n m).chainEnd (inputS Finset.univ τ)))) ∧
    (∀ a, (PrimeStratum p.asIdeal).rank - 1 ≤ a →
      Subsingleton (Affine.fixedGerms (R := ring n m) p a (C n m)
        (fun τ : Orderings m => (permute n τ).map))) := by
  obtain ⟨h,g,f⟩ := tensorLemma47 p hr
  exact ⟨fun a ha => (Affine.onStalk (R := ring n m) p a (model5 n m).complex).toEquiv.subsingleton_congr.mpr
    (h a ha),fun a ha => fixed_transfer p _ _ a (g a ha),fun a ha => fixed_transfer p _ _ a (f a ha)⟩

end IsoComm.V23.Sheaves
