import Proof.V19CovPuncRep

/-!
# Remark 3.3. The product decomposition on all reduced affine test objects
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k T B ι : Type}
    [Field k] [Algebra ℂ k] [CommRing T] [Algebra k T] [IsReduced T]
    [CommRing B] [Algebra k B] [IsReduced B]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (u : R n m →ₐ[ℂ] k) (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j)

/-- The reduced punctual Hilbert scheme of length `r` at `p`. -/
abbrev punctual (p : Fin 2 → k) (r : ℕ) := reduced (constant p r)

def blockEquiv (p : Fin 2 → k) {r : ℕ} (hr : 0 < r)
    (T : Type) [CommRing T] [Algebra k T] [IsReduced T] :
    Test (punctual p r) T ≃ Block T p r :=
  (fibreEquiv (constant p r) (single_inj p) (single_surj hr) (tuple_constant p r) T).trans
    (Equiv.subtypeEquivRight (single_profile p r))

lemma block_natural (p : Fin 2 → k) {r : ℕ} (hr : 0 < r)
    (F : Test (punctual p r) T) (f : T →ₐ[k] B) :
    blockEquiv p hr B (restrict F f) = onBlock f (blockEquiv p hr T F) := by
  have e := congrArg Subtype.val (fibre_natural (constant p r) (single_inj p)
    (single_surj hr) (tuple_constant p r) F f)
  exact Subtype.ext e

def productEquiv (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) (T : Type) [CommRing T] [Algebra k T] [IsReduced T] :
    Test (reduced u) T ≃ ∀ i, Test (punctual (c i) (multiplicities v i)) T :=
  (fibreEquiv u hc hs hv T).trans ((split T hc (multiplicities v)).trans
    (Equiv.piCongrRight (fun i => (blockEquiv (c i) (mult_pos v hs i) T).symm)))

lemma product_block (F : Test (reduced u) T) (i : ι) :
    blockEquiv (c i) (mult_pos v hs i) T (productEquiv u hc hs hv T F i) =
      split T hc (multiplicities v) (fibreEquiv u hc hs hv T F) i :=
  Equiv.apply_symm_apply _ _

theorem product_natural (F : Test (reduced u) T) (f : T →ₐ[k] B) :
    productEquiv u hc hs hv B (restrict F f) =
      fun i => restrict (productEquiv u hc hs hv T F i) f := by
  funext i
  apply (blockEquiv (c i) (mult_pos v hs i) B).injective
  rw [block_natural,product_block,product_block,fibre_natural,split_natural]

end IsoComm.V19.Hilb.Punctual
