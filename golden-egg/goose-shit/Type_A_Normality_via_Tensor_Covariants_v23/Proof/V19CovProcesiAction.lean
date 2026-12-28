import Proof.V19CovProcesiFunction

/-!
# Permutation and polynomial actions on the Procesi sheaf
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



open Hilb.External Hilb.Smooth Cx Coloring
variable {n m : ℕ}

def permutation (n : ℕ) (σ : Orderings m) : P n m ⟶ P n m :=
  overMap (pr₁ n m) (relabel n σ) (relabel_pr₁ n σ)

def polynomial (p : R n m) : P n m ⟶ P n m :=
  byFunction (pr₁ n m) ((pr₂ n m).appTop ((Scheme.ΓSpecIso (.of (R n m))).inv p))

lemma perm_one (n m : ℕ) : permutation n (1 : Orderings m) = 𝟙 _ := by
  refine (overMap_congr _ _ _ (relabel_id n m) (Category.id_comp _)).trans (overMap_id _)

lemma perm_mul (n : ℕ) (σ τ : Orderings m) :
    permutation n (σ * τ) = permutation n τ ≫ permutation n σ := by
  refine (overMap_congr _ _ _ (relabel_mul n σ τ) (by rw [Category.assoc,relabel_pr₁,
    relabel_pr₁])).trans (overMap_comp _ _ _ _ _)

variable (S : Finset (Fin (count n m))) (hS : S.Nonempty)

lemma chart_permutation (σ : Orderings m) (x : Sec (baseMap S hS) (P n m)) :
    chart S hS ((permutation n σ).app (baseOpen S hS) x) =
      permMap S σ (chart S hS x) := by
  have he := sections_natural (overOpen_eq S hS) (overOpen_eq S hS)
    (relabel n σ) (CommRingCat.ofHom (reorder S σ)) (relabel_chart S hS σ)
    (over_stable _ _ (relabel_pr₁ n σ) _)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

lemma chart_cut {X : Scheme.{0}} {B : CommRingCat.{0}} {f : Spec B ⟶ X} [IsOpenImmersion f]
    {V : X.Opens} (e : V = f ''ᵁ ⊤) (z : Γ(X, ⊤)) :
    (sections f V e).hom (cut z V) = (Scheme.ΓSpecIso _).hom (f.appTop z) := by
  rw [cut,sections_hom,← CommRingCat.comp_apply,← Category.assoc,Scheme.Hom.map_appLE]
  rw [show f.appLE ⊤ ⊤ _ = f.appTop from Scheme.Hom.appLE_eq_app _]
  rfl

lemma chart_value (p : R n m) : (chartIso S hS).hom
    (cut ((pr₂ n m).appTop ((Scheme.ΓSpecIso (.of (R n m))).inv p)) (overOpen S hS)) =
    onChart S p := by
  rw [chartIso,chart_cut,← CommRingCat.comp_apply ((pr₂ n m).appTop),
    ← Scheme.Hom.comp_appTop,orderedMap_pr₂,Glued.support,← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality,← CommRingCat.comp_apply,Iso.inv_hom_id_assoc]
  rfl

lemma chart_polynomial (p : R n m) (x : Sec (baseMap S hS) (P n m)) :
    chart S hS ((polynomial p).app (baseOpen S hS) x) = multMap S p (chart S hS x) := by
  exact (map_mul (chartIso S hS).hom.hom _ _).trans
    (congrArg (· * chart S hS x) (chart_value S hS p))

end IsoComm.V19.Hilb.Procesi
