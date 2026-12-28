import Proof.V19CovPuncClosed

/-!
# Remark 3.3. Product of reduced punctual Hilbert schemes

The isomorphism is in the category of schemes over the geometric field.
Each factor is itself a reduced fibre with its constant support tuple.
The proof includes the dimension of each factor and of the whole fibre.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k ι : Type} [Field k] [Algebra ℂ k]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (u : R n m →ₐ[ℂ] k) (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j)

abbrev factors (c : ι → Fin 2 → k) (v : Fin m → ι) (i : ι) :=
  punctual (c i) (multiplicities v i)

def decomposition (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) :
    NaturalEquiv (reduced u) (∏ᶜ factors c v) where
  app T := (productEquiv u hc hs hv T).trans (productTests (factors c v) T).symm
  natural {T B} _ _ _ _ _ _ p f := by
    apply (productTests (factors c v) B).injective
    funext i
    rw [productTests_natural,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply,product_natural]

/-- The geometric fibre split according to any enumeration of the distinct support points. -/
def productIso [IsAlgClosed k] (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) :
    reduced u ≅ ∏ᶜ factors c v := by
  have : AlgebraicGeometry.IsReduced (reduced u).left := reduction_reduced _
  have : AlgebraicGeometry.IsReduced (∏ᶜ factors c v).left :=
    product_reduced _ (fun i => reduction_reduced _)
  exact (decomposition u hc hs hv).iso

/-- No enumeration needs to be chosen. -/
def geometric_product [IsAlgClosed k] :
    reduced u ≅ ∏ᶜ factors (fun x : Set.range (tuple u) => x.val) (Set.rangeFactorization (tuple u)) :=
  productIso u Subtype.val_injective Set.rangeFactorization_surjective (fun _ => rfl)

omit [Field k] [Algebra ℂ k] [Fintype ι] in
lemma pair_inj (hc : Function.Injective c) :
    Function.Injective (fun i => (c i 0, c i 1)) := by
  intro i j h
  apply hc
  funext a
  fin_cases a
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

include hc hs hv in
theorem dimension :
    topologicalKrullDim (reduced u).left = (↑(m - Fintype.card ι) : WithBot ℕ∞) := by
  let : Algebra (R n m) k := u.toRingHom.toAlgebra
  have : IsScalarTower ℂ (R n m) k := IsScalarTower.of_algebraMap_eq fun z => (u.commutes z).symm
  have he : (Lower.config n m k).p = (fun i => (c i 0,c i 1)) ∘ v := by
    funext j
    rw [Function.comp_apply,hv]
    rfl
  change topologicalKrullDim (Glued.geo n m k).nilradical.subscheme = _
  rw [Glued.dimension_reduced_geo,Stratum.pfiber,Stratum.ps,he,← Finset.image_image,
    Finset.image_univ_of_surjective hs,Finset.card_image_of_injective _ (pair_inj hc),
    Finset.card_univ]

theorem punctual_dimension (p : Fin 2 → k) {r : ℕ} (hr : 0 < r) :
    topologicalKrullDim (punctual p r).left = (↑(r - 1) : WithBot ℕ∞) := by
  simpa only [Fintype.card_unit] using
    dimension (constant p r) (single_inj p) (single_surj hr) (tuple_constant p r)

end IsoComm.V19.Hilb.Punctual
