import Proof.Reduction
import Proof.RankTwo

noncomputable section
open Matrix
namespace IsoComm

lemma one_diag (g : GL (Fin 1) ℂ) (a : Fin 1 → ℂ) :
    g.val * diagonal a * (g⁻¹).val = diagonal a := by
  have hc : g.val * diagonal a = diagonal a * g.val := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Subsingleton.elim j i, mul_comm]
  rw [hc, mul_assoc, Units.mul_inv, mul_one]

lemma one_coord (g : GL (Fin 1) ℂ) (f : Coord 1) : actCoord g f = f := by
  apply Subtype.ext
  funext p
  change f.val (move g p) = f.val p
  obtain ⟨f,hf⟩ := f
  change f (move g p) = f p
  change f ∈ Algebra.adjoin ℂ (generators 1) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [x, one_diag]; rfl
    · simp only [y, one_diag]; rfl
    · rfl
    · rfl
  | algebraMap r => rfl
  | add _ _ _ _ h k => exact congrArg₂ (· + ·) h k
  | mul _ _ _ _ h k => exact congrArg₂ (· * ·) h k

theorem normal_one : IsIntegrallyClosed (Coord 1) := by
  apply (isIntegrallyClosed_iff (Rat 1)).mpr
  intro z hz
  let u : Norm 1 := ⟨z,hz⟩
  have h (g : GL (Fin 1) ℂ) : rho 1 g u = u := by
    apply Subtype.ext
    change actRat g z = z
    obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (Coord 1) z
    rw [← he, map_div₀, actRat_base, actRat_base, one_coord, one_coord]
  exact ⟨specialize 1 u, congrArg Subtype.val (invariant_specialize u h)⟩

theorem normalSL_one : IsIntegrallyClosed (CoordSL 1) := by
  have := normal_one
  exact normalSL_of_normal (by decide)

end IsoComm
