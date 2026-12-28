import Proof.V19CxFits

/-!
# The expansion isomorphism of Lemma 2.4

The map is linear over the full ring of eigenvalues and free plane
coordinates. Its inverse sends a decorated permutation in a chosen
summand to the corresponding permutation of all slots.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov

def unpack (x : Face n D) : Expanded n D :=
  (fits_exists D ((pack_surjective n D x).choose)).choose

lemma Fits.unpack_eq {F : Raw n m} {T : Expanded n D} (h : Fits F T) :
    unpack (pack n D F) = T :=
  ((fits_exists D _).choose_spec.eq_iff h).mp (pack_surjective n D (pack n D F)).choose_spec

lemma unpack_fits (D : Finset (Fin m)) (F : Raw n m) : Fits F (unpack (pack n D F)) := by
  obtain ⟨T,hT⟩ := fits_exists D F
  rw [hT.unpack_eq]
  exact hT

def expand (n : ℕ) (D : Finset (Fin m)) : Face n D →ₗ[Free n D] Expanded n D where
  toFun := unpack
  map_add' x y := by
    obtain ⟨F,rfl⟩ := pack_surjective n D x
    obtain ⟨G,rfl⟩ := pack_surjective n D y
    rw [← map_add]
    exact ((unpack_fits D F).add (unpack_fits D G)).unpack_eq
  map_smul' f x := by
    obtain ⟨F,rfl⟩ := pack_surjective n D x
    rw [free_smul,← map_smul]
    exact ((unpack_fits D F).smul f).unpack_eq

lemma expand_injective (n : ℕ) (D : Finset (Fin m)) : Function.Injective (expand n D) := by
  intro x y
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  obtain ⟨G,rfl⟩ := pack_surjective n D y
  exact ((unpack_fits D F).eq_iff (unpack_fits D G)).mpr

lemma expand_surjective (hg : generated n D.card) : Function.Surjective (expand n D) := by
  intro T
  obtain ⟨F,hF⟩ := fits_surjective hg T
  exact ⟨pack n D F,hF.unpack_eq⟩

def decomp (hg : generated n D.card) : Face n D ≃ₗ[Free n D] Expanded n D :=
  LinearEquiv.ofBijective (expand n D) ⟨expand_injective n D, expand_surjective hg⟩

theorem decomp_entry (hg : generated n D.card) (F : Raw n m) (e : Choice D)
    (r s : Word n D.card) :
    incl n D (tensorEntry n D (decomp hg (pack n D F) e) r s) =
      entry (outputWord D r) (inputWord e s) F :=
  (unpack_fits D F e r s).symm

theorem decomp_decorated (hg : generated n D.card) (e : Choice D) (σ : Orderings D.card)
    (f : Free n D) (H : TestPoly n D.card) :
    decomp hg (pack n D (decorated e σ f H)) = fragment e σ f H :=
  (fits_decorated e σ f H).unpack_eq

theorem decomp_inv (hg : generated n D.card) (e : Choice D) (σ : Orderings D.card)
    (f : Free n D) (H : TestPoly n D.card) :
    (decomp hg).symm (fragment e σ f H) = pack n D (decorated e σ f H) :=
  (decomp hg).symm_apply_eq.mpr (decomp_decorated hg e σ f H).symm

end IsoComm.V19.Cx
