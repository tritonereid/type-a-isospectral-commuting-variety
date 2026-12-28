import Proof.Local

/-!
# A necessary and sufficient elementary criterion for Theorem 1.1

For different labelled differences, cancellation of one modulo the other
is equivalent to the main theorem, rank by rank. Necessity follows by the
tangent estimate, and sufficiency by straightening at a single pair.
-/

noncomputable section
namespace IsoComm
variable {n : ℕ}

theorem eigB_injective (n : ℕ) : Function.Injective (@eigB n) := by
  intro i j h
  by_contra ne
  let p : Param n := (1,0,fun k => if k = i then 1 else 0)
  have e := congrArg (value p) h
  change (if i = i then (1:ℂ) else 0) = (if j = i then 1 else 0) at e
  simp [Ne.symm ne] at e

namespace Tangent

theorem LocalGenerator.atMostOne_B {P : Ideal (Coord n)} [P.IsPrime] {d a : Coord n}
    (h : LocalGenerator P d a) : atMostOne P := by
  have : CharZero (Residue P) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (Residue P)).injective
  obtain ⟨φ, hφ⟩ := rank_lower P h directions axes (generic_minor n)
  intro i j hij hj k l hki hkj hkl hk
  exact exclude_two φ hφ d
    (fun _ hv => residue_derivation P _ (h.vanish P _ hv)) hij hki.symm hkj.symm hkl.symm
    (fun _ hv => h.vanish P _ hv _ hj) (fun _ hv => h.vanish P _ hv _
      (by rw [← neg_sub]; exact P.neg_mem hk))

end Tangent

theorem regular_one_of_normal [IsIntegrallyClosed (Coord n)] (z : Rat n)
    (hz : RegularOn (@atMostOne n) z) :
    ∃ a : Coord n, algebraMap (Coord n) (Rat n) a = z := by
  by_contra h
  obtain ⟨c,hc⟩ := exists_prime_denominators h
  obtain ⟨d,a,hd⟩ := Tangent.localGenerator hc
  obtain ⟨s,hs,he⟩ := hz _ hc hd.atMostOne_B
  exact hs (denominators_le_mul c z (mem_denominators.mpr he))

theorem normal_transverse [IsIntegrallyClosed (Coord n)] : DistinctTransverse n := by
  intro i j k l hij hki hkj hkl
  let u := eigB i - eigB j
  let v := eigB k - eigB l
  let f := algebraMap (Coord n) (Rat n)
  have hu : u ≠ 0 := sub_ne_zero.mpr ((eigB_injective n).ne hij)
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hfu : f u ≠ 0 := by rw [← map_zero f]; exact hf.ne hu
  refine ⟨hu, ?_⟩
  intro a b h
  let z := f a / f u
  have hz : f u * z = f a := mul_div_cancel₀ _ hfu
  have hw : f v * z = f b := by
    apply mul_left_cancel₀ hfu
    rw [mul_left_comm,hz,← map_mul,← map_mul,h]
  have hr : RegularOn (@atMostOne n) z := by
    intro P hp hP
    by_cases hm : u ∈ P
    · exact ⟨v, hP i j hij hm k l hki hkj hkl, b, hw⟩
    · exact ⟨u, hm, a, hz⟩
  obtain ⟨c,hc⟩ := regular_one_of_normal z hr
  refine ⟨c,hf ?_⟩
  change f c = z at hc
  rw [map_mul,hc,hz]

theorem main_iff_transverse (hn : 0 < n) : Main n ↔ DistinctTransverse n := by
  rw [main_iff_normal hn]
  exact ⟨fun _ => normal_transverse, fun h => h.normal⟩

theorem theorem11_iff_transverse : Theorem11 ↔ ∀ n, 2 < n → DistinctTransverse n :=
  ⟨fun h n hn => (main_iff_transverse (by omega : 0 < n)).mp (h n (by omega)),
   theorem11_of_transverse⟩

end IsoComm
