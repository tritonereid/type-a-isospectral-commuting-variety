import Proof.StairAlong
import Proof.StairHeight

/-!
# Summing contributions with prescribed leading coefficient

The intermediate coefficients may vanish. This permits cancellation
between two determinant expansions before imposing the path order.
-/
noncomputable section
namespace IsoComm.Chart.Stair.Three
open MvPolynomial ModulePath

variable {n m d : ℕ} {P Q : PolyR n m} {a z : Idx n m} {p q : Y n}

structure Piece (d : ℕ) (a : Idx n m) (P : PolyR n m) (p : Y n) : Prop where
  space : Space d P
  leading : Leading a P
  coeff : slice a P = p

lemma Piece.zero (d : ℕ) (a : Idx n m) : Piece d a 0 0 :=
  ⟨.zero _,leading_of_slice (fun _ _ => slice_zero _),slice_zero _⟩

lemma Piece.sub (h : Piece d a P p) (g : Piece d a Q q) :
    Piece d a (P-Q) (p-q) := by
  refine ⟨h.space.sub g.space,leading_of_slice ?_,by rw [slice_sub,h.coeff,g.coeff]⟩
  intro z hz
  rw [slice_sub,h.leading.zero hz,g.leading.zero hz,sub_zero]

lemma Piece.sum {ι : Type*} (S : Finset ι) (P : ι → PolyR n m) (p : ι → Y n)
    (h : ∀ i, Piece d a (P i) (p i)) :
    Piece d a (∑ i ∈ S, P i) (∑ i ∈ S, p i) := by
  refine ⟨Space.sum fun i _ => (h i).space,leading_of_slice ?_,?_⟩
  · intro z hz
    rw [slice_sum]
    exact Finset.sum_eq_zero fun i _ => (h i).leading.zero hz
  rw [slice_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).coeff

lemma Piece.term (ha : Balanced d a) (p : Y n) :
    Piece d a (rename yVar p * mon a.2 a.1) p := by
  refine ⟨⟨{a},fun _ => p,by simpa,by simp [poly]⟩,?_,?_⟩
  · intro z hz hn
    rw [slice_term,ite_eq_right hn] at hz
    exact (hz rfl).elim
  rw [slice_term,ite_eq_left rfl]

lemma Piece.lower (hz : Balanced d z) (hl : Lower z a) (p : Y n) :
    Piece d a (rename yVar p * mon z.2 z.1) 0 := by
  have h := Piece.term hz p
  refine ⟨h.space,?_,h.leading.zero hl⟩
  intro b hb _
  by_cases he : b = z
  · exact he.symm ▸ hl
  exact (h.leading b hb he).trans hl

lemma Piece.realize (h : Piece d a P p) (hg : Generated d P)
    (hd : p ∣ factor (blockers a.1 a.2) a.2) : Realize d a := by
  obtain ⟨S,hs,he,hn⟩ := h.space.exact
  have hua : a ∈ S := by
    rw [hn,h.coeff]
    intro h0
    rw [h0,zero_dvd_iff] at hd
    exact (Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun _ hj =>
      sub_ne_zero.mpr (X_injective.ne (mem_blockers.mp hj).1.ne)) hd
  obtain ⟨f,hf⟩ := hd
  refine ⟨S,fun z => slice z P * f,hua,hs,fun z hz => h.leading z ((hn z).mp hz),?_,?_⟩
  · simp only [h.coeff,hf]
  rw [poly_scale,← he]
  exact hg.mul (y_zero f)

lemma realize_family (a : Idx n m) (P : Assign n d → PolyR n m)
    (p : Y n) (hd : p ∣ factor (blockers a.1 a.2) a.2)
    (hg : Generated d (∑ σ, P σ))
    (ht : ∀ σ, Piece d a (P σ) (if σ = 1 then p else 0)) :
    Realize d a := by
  have h := Piece.sum Finset.univ P (fun σ => if σ = 1 then p else 0) ht
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h.realize hg hd

end IsoComm.Chart.Stair.Three
