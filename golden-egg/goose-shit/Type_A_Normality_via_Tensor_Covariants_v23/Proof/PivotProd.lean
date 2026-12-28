import Proof.Pivot
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Products of pair factors

The linear differences for distinct unordered pairs of labels are pairwise
relatively prime. Thus the individual cut bounds hold simultaneously.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart
variable {n : ℕ} {i j k l : Fin n}

theorem prime_yDiff (h : i ≠ j) :
    Prime (X j - X i : MvPolynomial (Fin n) ℂ) := by
  let e := AlgEquiv.ofAlgHom (minusY i j) (plusY i j)
    (by apply MvPolynomial.algHom_ext; intro a; exact minus_plus h _)
    (by apply MvPolynomial.algHom_ext; intro a; by_cases ha : a = j <;> simp [ha,h])
  rw [show (X j - X i : MvPolynomial (Fin n) ℂ) = e (X j) by
    change _ = minusY i j (X j)
    simp]
  exact (MulEquiv.prime_iff e).mpr MvPolynomial.prime_X

theorem relPrime_yDiff (h : i ≠ j) (h' : k ≠ l) (he : (i,j) ≠ (k,l))
    (hf : (i,j) ≠ (l,k)) :
    IsRelPrime (X j - X i : MvPolynomial (Fin n) ℂ) (X l - X k) := by
  apply (prime_yDiff h).irreducible.isRelPrime_iff_not_dvd.mpr
  intro hd
  let f (u : Fin n) := if u = j then i else u
  have hz := map_dvd (MvPolynomial.rename (R := ℂ) f) hd
  rw [map_sub, map_sub, rename_X, rename_X, rename_X, rename_X,
    show f j = f i by simp [f], sub_self, zero_dvd_iff, sub_eq_zero, X_inj] at hz
  unfold f at hz
  grind

theorem yDiff_prod_dvd (s : Finset (Fin n × Fin n)) (e : Fin n → Fin n → ℕ)
    (ha : ∀ p ∈ s, p.swap ∉ s) {P : MvPolynomial (Fin n) ℂ}
    (hd : ∀ p ∈ s, (X p.2 - X p.1) ^ e p.1 p.2 ∣ P) :
    (∏ p ∈ s, (X p.2 - X p.1) ^ e p.1 p.2) ∣ P := by
  have hn (p : Fin n × Fin n) (hp : p ∈ s) : p.1 ≠ p.2 := by
    rintro h
    exact ha p hp ((show p.swap = p from Prod.ext h.symm h).symm ▸ hp)
  refine Finset.prod_dvd_of_isRelPrime ?_ hd
  intro p hp q hq hne
  have hflip : p ≠ q.swap := by rintro rfl; exact ha q hq hp
  exact (relPrime_yDiff (hn p hp) (hn q hq) hne hflip).pow

theorem yDiff_ordered_dvd (e : Fin n → Fin n → ℕ) {P : MvPolynomial (Fin n) ℂ}
    (hd : ∀ i j, i < j → (X j - X i) ^ e i j ∣ P) :
    (∏ j, ∏ i ∈ Finset.Iio j, (X j - X i) ^ e i j) ∣ P := by
  refine Finset.prod_dvd_of_isRelPrime ?_ fun j _ =>
    Finset.prod_dvd_of_isRelPrime ?_ (fun i hi => hd i j (Finset.mem_Iio.mp hi))
  · intro j _ l _ hjl
    refine IsRelPrime.prod_left fun i hi => IsRelPrime.prod_right fun k hk => ?_
    have hij := Finset.mem_Iio.mp hi
    have hkl := Finset.mem_Iio.mp hk
    exact (relPrime_yDiff hij.ne hkl.ne (by grind) (by grind)).pow
  · intro i hi k hk hik
    have hij := Finset.mem_Iio.mp hi
    have hkj := Finset.mem_Iio.mp hk
    exact (relPrime_yDiff hij.ne hkj.ne (by grind) (by grind)).pow

end IsoComm.Chart
