import Proof.V24SingleMarkFirst

/-! # The reduced union of diagonals in spectator-first order -/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open MvPolynomial

lemma evaluation (p : R m n) (x : CoordIndex n m → ℂ) :
    aeval x (exchange m n p) = aeval (x ∘ Sum.swap) p := by
  rw [aeval_eq_eval,aeval_eq_eval,exchange,renameEquiv_apply,eval_rename]
  rfl

theorem first_union (n : ℕ) (i : Fin m) :
    supportIdeal n {i} = vanishingIdeal ℂ
      (⋃ k : Fin n, {x : CoordIndex m n → ℂ |
        x (.inl (.inl i)) = x (.inr (.inl k)) ∧ x (.inl (.inr i)) = x (.inr (.inr k))}) := by
  ext p
  rw [support_mem,Taut.single_mark,mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    have hz := h (x ∘ Sum.swap) (Set.mem_iUnion.mpr ⟨k,hk⟩)
    rw [evaluation] at hz
    have he : (x ∘ Sum.swap) ∘ Sum.swap = x := by funext i; simp
    rw [he] at hz
    exact hz
  · intro h x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
    rw [evaluation]
    exact h (x ∘ Sum.swap) (Set.mem_iUnion.mpr ⟨k,hk⟩)

theorem first_reduced (n : ℕ) (i : Fin m) :
    IsReduced (R m n ⧸ supportIdeal n {i}) := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr
  intro p hp
  rw [support_mem,map_pow] at hp
  exact (support_mem p i).mpr (((Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mp
    (graphIdeal_radical n {i})) _ hp)


end IsoComm.V23.SingleMark
