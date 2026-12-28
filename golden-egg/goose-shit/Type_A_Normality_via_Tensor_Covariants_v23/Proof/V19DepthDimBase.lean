import Proof.V19DepthDimTower
import Proof.V19DepthDiagonal
import Proof.V19DepthCurveDiagonal

/-! # Dimension of a diagonal component and of an extra x-coordinate collision -/

noncomputable section
namespace IsoComm.V19.Hilb.Dimension
open scoped Classical
open Curve

lemma height_dim {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] :
    ringKrullDim (A ⧸ P) + (P.height : WithBot ℕ∞) ≤ ringKrullDim A := by
  let p : PrimeSpectrum A := ⟨P,inferInstance⟩
  have : Nonempty (PrimeSpectrum A) := ⟨p⟩
  have h : ringKrullDim (A ⧸ P) = (Order.coheight p : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient,Order.coheight_eq_krullDim_Ici]
    rfl
  rw [h,show P.height = Order.height p from p.height_eq_orderHeight,
    add_comm,← WithBot.coe_add,ringKrullDim,Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,
    WithBot.coe_le_coe]
  exact le_iSup (fun q : PrimeSpectrum A => Order.height q + Order.coheight q) p

variable {n m : ℕ}

lemma dim_planes (n m : ℕ) :
    ringKrullDim (R n m) = ↑(2 * (m+n)) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum,Fintype.card_fin]
  congr 1
  omega

variable (P : Ideal (R n m)) [P.IsPrime]

def Separates := ∀ i j : Fin m, px n i - px n j ∈ P → py n i - py n j ∈ P

omit [P.IsPrime] in
lemma strict_collision (h : ¬ Separates P) : (PrimeStratum P).diagonal < P := by
  refine lt_of_le_not_ge (Stratum.prime_diagonal_le P) (fun hh => h ?_)
  intro i j hij
  exact Stratum.prime_diagonal_le P (((PrimeStratum P).diff_Y (.inr i) (.inr j)).mpr
    (((PrimeStratum P).diff_X (.inr i) (.inr j)).mp (hh hij)))

omit [P.IsPrime] in
lemma card_le (rep : Fin m → Fin m) (D : Finset (Fin m))
    (hr : ∀ i ∈ D, rep i ∉ D) (hx : ∀ i ∈ D, dx n rep i ∈ P)
    (hy : ∀ i ∈ D, dy n rep i ∈ P) : D.card ≤ (PrimeStratum P).pfiber := by
  let s := PrimeStratum P
  have he : s.ps ⊆ Dᶜ.image s.p := by
    intro x h
    obtain ⟨i,rfl⟩ := (s.mem_ps x).mp h
    by_cases hi : i ∈ D
    · exact Finset.mem_image.mpr ⟨rep i,Finset.mem_compl.mpr (hr i hi),
        (show s.p i = s.p (rep i) from
          Prod.ext (Ideal.Quotient.eq.mpr (hx i hi)) (Ideal.Quotient.eq.mpr (hy i hi))).symm⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_compl.mpr hi,rfl⟩
  have hc := (Finset.card_le_card he).trans Finset.card_image_le
  rw [Finset.card_compl,Fintype.card_fin] at hc
  have hd := Finset.card_le_univ D
  rw [Fintype.card_fin] at hd
  change D.card ≤ m - s.ps.card
  omega

lemma dim_base :
    ringKrullDim (R n m ⧸ P) +
      ↑(2 * (PrimeStratum P).pfiber + if Separates P then 0 else 1) ≤
      (↑(2 * (m+n)) : WithBot ℕ∞) := by
  rw [← dim_planes]
  refine le_trans (add_le_add_right ?_ _) (height_dim P)
  rw [← WithBot.coe_natCast,WithBot.coe_le_coe]
  have hf : (PrimeStratum P).pfiber ≤ (PrimeStratum P).rank :=
    (Nat.le_add_right _ _).trans (PrimeStratum P).inequality7
  split
  · refine le_trans ?_ (Ideal.height_mono (Stratum.prime_diagonal_le P))
    rw [Stratum.codimension,Nat.cast_le]
    omega
  · next h =>
    refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime (strict_collision P h))
    rw [Stratum.codimension,← Nat.cast_one (R:=ℕ∞),← Nat.cast_add,Nat.cast_le]
    omega

end IsoComm.V19.Hilb.Dimension
