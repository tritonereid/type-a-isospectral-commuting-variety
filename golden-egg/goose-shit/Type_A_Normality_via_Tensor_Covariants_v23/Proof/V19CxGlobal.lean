import Proof.V19DepthCurveY
import Proof.V19DepthIntersection
import Proof.PivotProd

/-!
# Global rational sections of the two Vandermonde charts are polynomials
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Coloring MvPolynomial Matrix Curve

lemma diff_relPrime (n : ℕ) {i j k l : Fin m} (h : i ≠ j) (h' : k ≠ l) :
    IsRelPrime (px n j - px n i) (py n l - py n k) := by
  let e := Fintype.equivFin (CoordIndex n m)
  apply IsRelPrime.of_map (renameEquiv ℂ e)
  rw [map_sub,map_sub]
  simp only [px,py,renameEquiv_apply,rename_X]
  apply IsoComm.Chart.relPrime_yDiff
  · simpa only [Ne,e.injective.eq_iff,Sum.inr.injEq,Sum.inl.injEq] using h
  · simpa only [Ne,e.injective.eq_iff,Sum.inr.injEq] using h'
  · simp [e.injective.eq_iff]
  · simp [e.injective.eq_iff]

lemma relPrime_powers (n m : ℕ) :
    IsRelPrime (delta n (powers m)) (delta n (yPowers m)) := by
  have hx : evalMatrix n (powers m) = vandermonde (px n) := by
    ext k j
    simp [evalMatrix,powers,vandermonde_apply]
  have hy : evalMatrix n (yPowers m) = vandermonde (py n) := by
    ext k j
    simp [evalMatrix,yPowers,vandermonde_apply]
  rw [delta,delta,hx,hy,det_vandermonde,det_vandermonde]
  refine IsRelPrime.prod_left fun i _ => IsRelPrime.prod_left fun j hj =>
    IsRelPrime.prod_right fun k _ => IsRelPrime.prod_right fun l hl => ?_
  exact diff_relPrime _ (Finset.mem_Ioi.mp hj).ne (Finset.mem_Ioi.mp hl).ne

lemma two_fractions {x : K n m} {u v p q : R n m} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : IsRelPrime u v) (hp : embed n m p / embed n m u = x)
    (hq : embed n m q / embed n m v = x) : ∃ r, embed n m r = x := by
  have he := (div_eq_div_iff (mt embed_zero.mp hu) (mt embed_zero.mp hv)).mp
    (hp.trans hq.symm)
  rw [← map_mul,← map_mul,(embed_inj n m).eq_iff] at he
  obtain ⟨r,hr⟩ := h.dvd_of_dvd_mul_right (show u ∣ p*v by rw [he]; exact dvd_mul_left _ _)
  refine ⟨r,?_⟩
  rw [← hp,hr,map_mul,mul_div_cancel_left₀ _ (mt embed_zero.mp hu)]

lemma polynomial {x : K n m} (hx : x ∈ ordered n m (xs n m)) (hy : x ∈ ordered n m (ys n m)) :
    ∃ p, embed n m p = x := by
  obtain ⟨d,p,_,hp⟩ := represented_of_mem hx
  obtain ⟨e,q,_,hq⟩ := represented_of_mem hy
  simp only [den,xs,ys,Finset.prod_singleton,index_x,index_y,← map_pow] at hp hq
  exact two_fractions (pow_ne_zero d (powers_ne n m)) (pow_ne_zero e (yPowers_ne n m))
    (relPrime_powers n m).pow hp hq

/-- Incidences specified by the spectator subset J. -/
def supportIdeal (m : ℕ) (J : Finset (Fin n)) : Ideal (R n m) :=
  ⨅ i ∈ J, ⨅ k : Fin m, RingHom.ker (graph i k).toRingHom

lemma mem_supportIdeal {J : Finset (Fin n)} {p : R n m} :
    p ∈ supportIdeal m J ↔ ∀ i ∈ J, ∀ k, graph i k p = 0 := by
  simp only [supportIdeal,Submodule.mem_iInf]
  rfl

lemma section_poly (hS : S.Nonempty) {J : Finset (Fin n)} {p : R n m} :
    embed n m p ∈ sections S J ↔ p ∈ supportIdeal m J := by
  simp only [sections_iff hS,poly_mem,true_and,vanishes_poly,mem_supportIdeal]

theorem global_plain {J : Finset (Fin n)} {x : K n m} :
    (∀ S : Finset (Fin (count n m)), S.Nonempty → x ∈ sections S J) ↔
      ∃ p ∈ supportIdeal m J, embed n m p = x := by
  constructor
  · intro h
    have hx := h (xs n m) (Finset.singleton_nonempty _)
    have hy := h (ys n m) (Finset.singleton_nonempty _)
    obtain ⟨p,rfl⟩ := polynomial (reg_section hx) (reg_section hy)
    exact ⟨p,(section_poly (Finset.singleton_nonempty _)).mp hx,rfl⟩
  · rintro ⟨p,hp,rfl⟩ S hS
    exact (section_poly hS).mpr hp

end IsoComm.V19.Hilb.Incidence
