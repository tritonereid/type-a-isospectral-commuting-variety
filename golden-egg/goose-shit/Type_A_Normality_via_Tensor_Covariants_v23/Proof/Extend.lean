import Proof.ChartDifferentials
import Proof.Statement
import Mathlib.Algebra.CharP.Algebra

/-!
# Extension from normality for the type A isospectral commuting variety

We avoid the flatness input by a direct dimension estimate. A prime denominator
on a normal chart is locally principal. Its tangent directions have dimension
at least n²+n, and at most one of these dimensions is lost in passing to field
derivations on its residue field. A triple equality among the b's would leave
at most n−2 parameters for their derivatives. The remaining field directions
have dimension at most n² by the trace pairing, giving a contradiction.
-/

noncomputable section
open Module

namespace IsoComm

namespace Tangent

variable {n : ℕ} {L : Type*} [Field L] [Algebra ℂ L] [Algebra (Coord n) L]

def restrictions (d : Coord n) (s : Finset (Fin n))
    (φ : (Index n → L) →ₗ[L] Derivation ℂ (Coord n) L) :
    (Index n → L) →ₗ[L] L × (s → L) where
  toFun v := (φ v d, fun i => φ v (eigB i.val))
  map_add' v w := by ext <;> simp
  map_smul' a v := by ext <;> simp

theorem exclude_two [CharZero L]
    (φ : (Index n → L) →ₗ[L] Derivation ℂ (Coord n) L) (hφ : Function.Injective φ)
    (d : Coord n) (hD : ∀ v, φ v d = 0 → FieldDirection (φ v))
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hlk : l ≠ k)
    (hj : ∀ v, φ v d = 0 → φ v (eigB i - eigB j) = 0)
    (hk : ∀ v, φ v d = 0 → φ v (eigB l - eigB k) = 0) : False := by
  let s := (Finset.univ.erase j).erase k
  have hcard : s.card = n - 1 - 1 := by
    have hm : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩
    rw [show s = _ from rfl, Finset.card_erase_of_mem hm,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let R := restrictions d s φ
  let J := LinearMap.ker R
  have hd (v : J) : φ v.val d = 0 := congrArg Prod.fst (show R v.val = 0 from v.property)
  have he (v : J) (l : Fin n) (hl : l ∈ s) : φ v.val (eigB l) = 0 :=
    congrFun (congrArg Prod.snd (show R v.val = 0 from v.property)) ⟨l,hl⟩
  have hb' (v : J) (p : Fin n) (hpk : p ≠ k) : φ v.val (eigB p) = 0 := by
    by_cases hp : p = j
    · subst p
      have hi := he v i (Finset.mem_erase.mpr
        ⟨hik, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩⟩)
      exact (sub_eq_zero.mp (by rw [← map_sub]; exact hj v.val (hd v) :
        φ v.val (eigB i) - φ v.val (eigB j) = 0)).symm.trans hi
    exact he v p (Finset.mem_erase.mpr ⟨hpk, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩⟩)
  have hb (v : J) (p : Fin n) : φ v.val (eigB p) = 0 := by
    by_cases hp : p = k
    · subst p
      exact (sub_eq_zero.mp (by rw [← map_sub]; exact hk v.val (hd v) :
        φ v.val (eigB l) - φ v.val (eigB k) = 0)).symm.trans (hb' v l hlk)
    exact hb' v p hp
  have hker : finrank L (LinearMap.ker R) ≤ n * n := rank_fixed_B
    (φ.comp J.subtype) (hφ.comp J.subtype_injective) (fun v => hD _ (hd v)) hb
  have hr : finrank L (LinearMap.range R) ≤ 1 + (n - 1 - 1) := by
    have := (LinearMap.range R).finrank_le
    rwa [finrank_prod, finrank_self, finrank_pi, Fintype.card_coe, hcard] at this
  have htotal := R.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at htotal
  omega

theorem exclude_triple [CharZero L]
    (φ : (Index n → L) →ₗ[L] Derivation ℂ (Coord n) L) (hφ : Function.Injective φ)
    (d : Coord n) (hD : ∀ v, φ v d = 0 → FieldDirection (φ v))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∀ v, φ v d = 0 → φ v (eigB i - eigB j) = 0)
    (hk : ∀ v, φ v d = 0 → φ v (eigB i - eigB k) = 0) : False :=
  exclude_two φ hφ d hD hij hik hjk hik hj hk

/-- No locally principal prime of the chart can have two such b-differences.
This estimate is independent of whether the coordinate ring is normal. -/
theorem LocalGenerator.noTriple_B {P : Ideal (Coord n)} [P.IsPrime] {d a : Coord n}
    (h : LocalGenerator P d a)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : eigB i - eigB j ∈ P) (hk : eigB i - eigB k ∈ P) : False := by
  have : CharZero (Residue P) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (Residue P)).injective
  obtain ⟨φ, hφ⟩ := rank_lower P h directions axes (generic_minor n)
  exact exclude_triple φ hφ d
    (fun _ hv => residue_derivation P _ (h.vanish P _ hv)) hij hik hjk
    (fun _ hv => h.vanish P _ hv _ hj) (fun _ hv => h.vanish P _ hv _ hk)

end Tangent

variable {n : ℕ}

/-- In a normal coordinate ring every rational function regular away from
triple coincidences is a coordinate function. -/
theorem regular_of_normal [IsIntegrallyClosed (Coord n)] (z : Rat n)
    (hz : RegularOn (noTriple (@eigA n) (@eigB n)) z) :
    ∃ a : Coord n, algebraMap (Coord n) (Rat n) a = z := by
  by_contra h
  obtain ⟨c,hc⟩ := exists_prime_denominators h
  obtain ⟨d,a,hd⟩ := Tangent.localGenerator hc
  have hopen : noTriple (@eigA n) (@eigB n)
      (denominators (Coord n) (algebraMap (Coord n) (Rat n) c * z)) := by
    intro i j k hij hik hjk he
    exact hd.noTriple_B hij hik hjk he.2.2.1 he.2.2.2
  obtain ⟨s, hs, he⟩ := hz _ hc hopen
  exact hs (denominators_le_mul c z (mem_denominators.mpr he))

/-- The restriction map on actual sections of the affine scheme is bijective. -/
theorem extension_of_normal [IsIntegrallyClosed (Coord n)] :
    Extension (@eigA n) (@eigB n) :=
  extension_of_fractions _ _ (eigA_injective n) regular_of_normal

end IsoComm
