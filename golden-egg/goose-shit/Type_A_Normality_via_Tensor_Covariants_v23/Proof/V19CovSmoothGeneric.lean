import Proof.V19CovSmoothGenerators
import Proof.V19CovStrictNoether

/-!
# Generic rank of the invariant tangent module

Power sums recover the derivative of each ordered coordinate in the
generic field. The Vandermonde matrices are invertible there.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Cx Coloring Matrix MvPolynomial Module LinearMap
open scoped Classical nonZeroDivisors
variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma power_test (D : Derivation ℂ (K n m) (K n m)) (x : Fin m → R n m)
    (hi : Function.Injective x) (h : ∀ σ : Orderings m, ∀ i, qPoly σ (x i) = x (σ i))
    (hD : D.compAlgebraMap (A S) = 0) :
    ∀ i, D (embed n m (x i)) = 0 := by
  let y := embed n m ∘ x
  have hd : (vandermonde y)ᵀ.det ≠ 0 := by
    rw [det_transpose,det_vandermonde_ne_zero_iff]
    exact (embed_inj _ _).comp hi
  suffices h₀ : D ∘ y = 0 from congrFun h₀
  apply Matrix.mulVec_injective_of_det_ne_zero hd
  rw [mulVec_zero]
  funext j
  let p := ∑ i, x i ^ (j.val+1)
  have hp : fixed (embed n m p) := by
    intro σ
    rw [perm_embed]
    simp only [p,map_sum,map_pow,h]
    exact Equiv.sum_comp σ (fun i => embed n m (x i) ^ (j.val+1))
  have he : D (embed n m p) = 0 :=
    DFunLike.congr_fun hD (⟨_,poly_mem S p,hp⟩ : A S)
  apply mul_left_cancel₀ (show ((j.val+1 : ℕ) : K n m) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  simp only [p,map_sum,map_pow,Derivation.leibniz_pow,Nat.add_sub_cancel,
    smul_eq_mul,nsmul_eq_mul] at he
  simpa only [mulVec,dotProduct,transpose_apply,vandermonde_apply,
    Function.comp_apply,y,Finset.mul_sum,Pi.zero_apply,mul_zero] using he

lemma fix_var (D : Derivation ℂ (K n m) (K n m)) (hD : D.compAlgebraMap (A S) = 0)
    (j : CoordIndex n m) : D (embed n m (X j)) = 0 := by
  rcases j with (i|i)|(l|l)
  · exact DFunLike.congr_fun hD (sx S i)
  · exact DFunLike.congr_fun hD (sy S i)
  · exact power_test D (px n) (px_inj n m) (fun σ k => q_px σ k) hD l
  · have hi : Function.Injective (@py m n) := by
      intro i j h
      simpa [py] using (X_injective (R := ℂ) h : (Sum.inr (.inr i) : CoordIndex n m) =
        .inr (.inr j))
    exact power_test D (py n) hi (fun σ k => q_py σ k) hD l

set_option synthInstance.maxHeartbeats 100000 in
theorem generic_rank (a : ↥S) :
    2*(m+n) ≤ finrank (K n m) (Derivation ℂ (A S) (K n m)) := by
  have : Algebra.FormallyEtale (R n m) (K n m) :=
    Algebra.FormallyEtale.of_isLocalization (R n m)⁰
  let d (i : CoordIndex n m) : Derivation ℂ (R n m) (K n m) :=
    mkDerivation ℂ (fun j => if j = i then 1 else 0)
  choose D hD using fun i => Strict.extend (d i)
  let T := (Derivation.compAlgebraMapL ℂ (A S) (K n m) (K n m)).comp
    (Strict.combine (L := K n m) D)
  have h : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    funext j
    have he := fix_var (S := S) (Strict.combine D x) hx j
    change (∑ i, x i • D i) (algebraMap (R n m) (K n m) (X j)) = 0 at he
    simpa [LinearMap.sum_apply,hD,d,mkDerivation_X,smul_eq_mul,-Fintype.sum_sum_type] using he
  have := (chart_bound a (K n m)).1
  have hle := LinearMap.finrank_le_finrank_of_injective h
  simp only [finrank_pi,CoordIndex,Fintype.card_sum,Fintype.card_fin] at hle
  omega

end IsoComm.V19.Hilb.Smooth
