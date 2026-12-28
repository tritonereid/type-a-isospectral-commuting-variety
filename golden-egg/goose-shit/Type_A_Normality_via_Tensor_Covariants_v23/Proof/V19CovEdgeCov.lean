import Proof.V19CovEdgeDepth
import Proof.V19CovEdgeTrace

/-!
# The obstruction with covariant target

The degree-r component factors through its ordinary image module.
The trace tests make this image vanish at every rank-r prime. Its support
is consequently in rank at least r+1, where Lemma 4.5 rules out any
map to the degree-r term.
-/

noncomputable section
namespace IsoComm.V19.Edge
open Hilb Cx CategoryTheory
open scoped Classical
variable {n m r : ℕ}

lemma sum_f {R : Type} [CommRing R] {X Y : Hyper.Complex R} {ι : Type} [Fintype ι]
    (φ : ι → (X ⟶ Y)) (r : ℕ) : (∑ i, φ i).f r = ∑ i, (φ i).f r :=
  (HomologicalComplex.eval (ModuleCat R) (.up ℕ) r).map_sum φ Finset.univ

def cov_test (H : R n m) : (covCube n m).complex ⟶ (covCube n m).complex :=
  (multiply H).map ≫ ∑ τ : Orderings m, (permute n τ).map

lemma cov_test_apply (H : R n m) (x : term n m r) :
    ((cov_test H).f r).hom x = ∑ τ, termS n r τ (termQ r H x) := by
  change ((cov_test H).f r).hom x = ∑ τ, ((permute n τ).map.f r).hom (((multiply H).map.f r).hom x)
  change (covCube n m).complex.X r at x
  rw [cov_test,HomologicalComplex.comp_f,sum_f,ModuleCat.hom_comp,
    LinearMap.comp_apply,ModuleCat.hom_sum,LinearMap.sum_apply]

lemma cov_test_stalk (P : Ideal (R n m)) [P.IsPrime] (e : (PrimeStratum P).rank = r)
    (x : term n m r) (hx : ∀ H : R n m, ((cov_test H).f r).hom x = 0) :
    ∃ u ∉ P, u • x = 0 := by
  let π := LocalizedModule.mkLinearMap P.primeCompl (term n m r)
  have h : π x ∈ blind P r := by
    intro H
    have e' (τ : Orderings m) : stalkS P r τ (stalkQ P r H (π x)) =
        π (termS n r τ (termQ r H x)) := by
      change stalkS P r τ (stalkQ P r H (LocalizedModule.mk x 1)) = _
      rw [LocalizedModule.map_mk,LocalizedModule.map_mk]
      rfl
    simp only [e',← map_sum,← cov_test_apply,hx]
    exact map_zero π
  rw [blind_zero P e] at h
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl π).mp h
  exact ⟨s.val,s.property,hs⟩

variable [NeZero n] (N : ModuleCat.{0} (R n m))

theorem cov_term (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (g : N ⟶ (covCube n m).complex.X r)
    (hg : ∀ H : R n m, g ≫ (cov_test H).f r = 0) : g = 0 := by
  let M := LinearMap.range g.hom
  have hs' : ∀ p ∈ Module.support (R n m) M, r+1 ≤ (PrimeStratum p.asIdeal).rank := by
    intro p hp
    have hle := hs p ((Module.support_subset_of_surjective g.hom.rangeRestrict
      g.hom.surjective_rangeRestrict) hp)
    rcases hle.eq_or_lt with e|h
    · obtain ⟨x,hx⟩ := Module.mem_support_iff'.mp hp
      obtain ⟨y,hy⟩ := x.property
      obtain ⟨s,hs,hz⟩ := cov_test_stalk p.asIdeal e.symm x.val (fun H => by
        rw [← hy]
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hg H)) y)
      exact (hx s hs (Subtype.ext hz)).elim
    · exact h
  let I := ModuleCat.of (R n m) M
  have hd := cov_depth I hs' r
  have hn : 0 < I.depth ((covCube n m).complex.X r) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hd
  have : Subsingleton (M →ₗ[R n m] (covCube n m).complex.X r) :=
    not_nontrivial_iff_subsingleton.mp
      (fun h => hn.ne' ((ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).mpr h))
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => DFunLike.congr_fun (Subsingleton.elim M.subtype 0)
    (g.hom.rangeRestrict x)

end IsoComm.V19.Edge

namespace IsoComm.V19.Hilb
open Cx CategoryTheory DerivedCategory Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard

theorem cov_edge {n m : ℕ} [NeZero n] (N : ModuleCat.{0} (R n m)) (r : ℕ)
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (hz : ∀ p ∈ Module.support (R n m) N, (PrimeStratum p.asIdeal).rank = r →
      Function.Injective (PrimeStratum p.asIdeal).z)
    (f : (singleFunctor _ (r : ℤ)).obj N ⟶ image (covCube n m).complex)
    (h : ∀ H : R n m,
      f ≫ imageMap ((multiply H).map ≫ ∑ τ : Orderings m, (permute n τ).map) = 0) : f = 0 :=
  Edge.edge_nat _ N r Edge.cov_test (Edge.cov_strict N hs hz) (Edge.cov_term N hs) f h

end IsoComm.V19.Hilb
