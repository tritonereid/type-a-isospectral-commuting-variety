import Proof.V19CovStrictBound

/-!
# Strict dimension drop outside a separating curvilinear open

For a prime of the plane configuration ring, choose a linear coordinate
separating its distinct support points. On any ordered chart the part
of the special fiber where this coordinate fails to generate the
tautological algebra has dimension strictly less than the fiber bound.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open scoped Classical TensorProduct
variable {n m : ℕ} (P : Ideal (R n m)) [P.IsPrime] {S : Finset (Fin (count n m))}

lemma Strict.label_card (c : ℂ)
    (h : ∀ i j : Fin m, Curve.primary n c i - Curve.primary n c j ∈ P → py n i - py n j ∈ P) :
    (labels (algebraMap (R n m) P.ResidueField) c).toFinset.card = (PrimeStratum P).ps.card := by
  let r := Ideal.Quotient.mk P
  let g := algebraMap (R n m ⧸ P) P.ResidueField
  let f : (R n m ⧸ P) × (R n m ⧸ P) → P.ResidueField :=
    fun z => g (z.1 + r (MvPolynomial.C c) * z.2)
  let s := PrimeStratum P
  have hf (i : Fin m) : f (s.p i) = g (r (Curve.primary n c i)) := by
    rw [Curve.primary,map_add r,map_mul r]
    rfl
  have hi : Set.InjOn f (s.ps : Set _) := by
    intro x hx y hy he
    obtain ⟨i,rfl⟩ := (s.mem_ps x).mp hx
    obtain ⟨j,rfl⟩ := (s.mem_ps y).mp hy
    rw [hf,hf] at he
    have hh : r (Curve.primary n c i) = r (Curve.primary n c j) :=
      P.injective_algebraMap_quotient_residueField he
    have hy' : r (py n i) = r (py n j) :=
      Ideal.Quotient.eq.mpr (h i j (Ideal.Quotient.eq.mp hh))
    rw [Curve.primary,Curve.primary,map_add r,map_add r,map_mul r,map_mul r,hy'] at hh
    exact Prod.ext (show r (px n i) = r (px n j) from add_right_cancel hh) hy'
  have hs : (labels (algebraMap (R n m) P.ResidueField) c).toFinset = s.ps.image f := by
    ext z
    rw [Stratum.ps,Finset.image_image]
    simp only [labels,List.mem_toFinset,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,
      true_and]
    rfl
  rw [hs,Finset.card_image_of_injOn hi]

theorem fiber_dim_strict (a : ↥S) (c : ℂ)
    (h : ∀ i j : Fin m,
      px n i + MvPolynomial.C c * py n i - (px n j + MvPolynomial.C c * py n j) ∈ P →
      py n i - py n j ∈ P) :
    ringKrullDim (P.Fiber (ordered n m S) ⧸
      Ideal.span {(1 : P.ResidueField) ⊗ₜ[R n m] tiltedRatio a c}) + 1 ≤
        (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  have : CharZero P.ResidueField := charZero_of_injective_algebraMap
    (algebraMap ℂ P.ResidueField).injective
  have ht := Strict.cut_dim P.ResidueField a c
  rw [Strict.label_card P c h] at ht
  exact ht

theorem fiber_dim_strict_x (a : ↥S)
    (h : ∀ i j : Fin m, px n i - px n j ∈ P → py n i - py n j ∈ P) :
    ringKrullDim (P.Fiber (ordered n m S) ⧸
      Ideal.span {(1 : P.ResidueField) ⊗ₜ[R n m]
        (⟨ratio (powers m) (index n m a.val),ratio_mem _ a.property⟩ : U S)}) + 1 ≤
        (↑(PrimeStratum P).pfiber : WithBot ℕ∞) := by
  have ht := fiber_dim_strict P a 0 (by simpa using h)
  rw [tiltedRatio_zero] at ht
  exact ht

end IsoComm.V19.Hilb
