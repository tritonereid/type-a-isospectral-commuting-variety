import Proof.Statement
import Proof.RankOne

noncomputable section
namespace IsoComm

variable {n : ℕ}

/-- Pull a regular fraction back by centering. The two lists of pairwise
differences are unchanged, so the pullback remains regular on the same open. -/
theorem regularSL_of_regular (hn : 0 < n)
    (h : ∀ z : Rat n, RegularOn (noTriple (@eigA n) (@eigB n)) z →
      ∃ a : Coord n, algebraMap (Coord n) (Rat n) a = z)
    (z : FractionRing (CoordSL n)) (hz : RegularOn (noTriple (@eigASL n) (@eigBSL n)) z) :
    ∃ a : CoordSL n, algebraMap (CoordSL n) (FractionRing (CoordSL n)) a = z := by
  let j := algebraMap (Coord n) (Rat n)
  let k := algebraMap (CoordSL n) (FractionRing (CoordSL n))
  let i := (slIncl n).toRingHom
  let r := (slRestrict n).toRingHom
  have hi : Function.LeftInverse r i := sl_leftInverse hn
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hji : Function.Injective (j.comp i) := hj.comp hi.injective
  let ψ : FractionRing (CoordSL n) →+* Rat n := IsFractionRing.lift hji
  have hψ (a) : ψ (k a) = j (i a) := IsFractionRing.lift_algebraMap hji a
  have hh : RegularOn (noTriple (@eigA n) (@eigB n)) (ψ z) := by
    intro P hp hP
    have ht : noTriple (@eigASL n) (@eigBSL n) (Ideal.comap i P) := by
      intro u v w huv huw hvw he
      apply hP u v w huv huw hvw
      obtain ⟨e₁,e₂,e₃,e₄⟩ := he
      rw [←incl_sub_A, ←incl_sub_A, ←incl_sub_B, ←incl_sub_B]
      exact ⟨e₁,e₂,e₃,e₄⟩
    obtain ⟨s,hs,a,ha⟩ := hz _ (hp.comap i) ht
    refine ⟨i s, hs, i a, ?_⟩
    change j (i s) * ψ z = j (i a)
    rw [←hψ, ←hψ, ←map_mul, show k s * z = k a from ha]
  obtain ⟨a,ha⟩ := h _ hh
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (CoordSL n) z
  have hk : k v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  have he' : z * k v = k u := (eq_div_iff hk).mp he.symm
  have hae : a * i v = i u := by
    apply hj
    rw [map_mul, show j a = ψ z from ha, ← hψ, ← hψ, ← map_mul, he']
  have hra : r a * v = u := by
    simpa only [map_mul, hi v, hi u] using congrArg r hae
  refine ⟨r a, mul_right_cancel₀ hk ?_⟩
  change k (r a) * k v = z * k v
  rw [← map_mul, hra, he']

theorem main_of_normal_regular (hn : 0 < n) (hc : IsIntegrallyClosed (Coord n))
    (h : ∀ z : Rat n, RegularOn (noTriple (@eigA n) (@eigB n)) z →
      ∃ a : Coord n, algebraMap (Coord n) (Rat n) a = z) :
    Main n :=
  ⟨hc, normalSL_of_normal hn,
    extension_of_fractions _ _ (eigA_injective n) h,
    extension_of_fractions _ _ (eigASL_injective n) (regularSL_of_regular hn h)⟩

theorem main_one : Main 1 :=
  ⟨normal_one, normalSL_one, extension_small (by decide) _ _, extension_small (by decide) _ _⟩

theorem main_two : Main 2 :=
  ⟨normal_two, normalSL_two, extension_small (by decide) _ _, extension_small (by decide) _ _⟩

theorem main_small (hn : 0 < n) (hn' : n ≤ 2) : Main n := by
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · exact main_one
  · exact main_two

end IsoComm
