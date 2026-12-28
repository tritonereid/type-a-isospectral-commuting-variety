import Proof.WordSplit
import Proof.Antisym
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Polynomial decomposition under a transposition

Pass from the triangular word argument to ordinary polynomials. Division
by the first coordinate preserves each collapsed-slot equation because
the image of that coordinate is still a nonzero variable.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart
namespace Word
variable {n r D : ℕ}

theorem exps_sw (m : Word (n+2) r D) :
    m.exps.mapDomain (permuteColsVar (flip n)) = m.sw.exps := by
  have h : Function.Involutive (permuteColsVar (r := r) (flip n)) := by
    rintro (⟨a,k⟩|k|k) <;> simp [permuteColsVar]
  ext s
  have he : m.exps.mapDomain (permuteColsVar (flip n)) s =
      m.exps (permuteColsVar (flip n) s) :=
    by simpa only [h s] using (Finsupp.mapDomain_apply_of_injective h.injective m.exps (permuteColsVar (flip n) s))
  rw [he]
  rcases s with ⟨a,k⟩|k|k <;> rfl

theorem poly_refl (F : Family (n+2) r D) :
    poly (refl F) = permuteCols (flip n) (poly F) := by
  rw [poly,poly,map_sum]
  refine Finset.sum_bij' (fun q _ => q.sw) (fun q _ => q.sw)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => sw_sw _) (fun _ _ => sw_sw _) ?_
  intro q _
  rw [map_mul,permuteCols,rename_monomial,exps_sw,sw_sw,refl,sy,rename_rename,rename_rename]
  rfl

theorem poly_dy (F : Family (n+2) r D) :
    poly (dy n • F) = (X (yVar 1) - X (yVar 0)) * poly F := by
  simp only [poly,Pi.smul_apply,smul_eq_mul,map_mul,dy,map_sub,rename_X,
    Finset.mul_sum,mul_assoc]

theorem First.poly_dvd {F : Family (n+2) r D} (h : First F) :
    X (xVar 0) ∣ poly F := by
  apply Finset.dvd_sum
  intro q _
  by_cases hq : q.x 0 = 0
  · rw [h q hq,map_zero,zero_mul]; exact dvd_zero _
  refine dvd_mul_of_dvd_right (X_dvd_monomial.mpr (.inr ?_)) _
  exact fun e => hq (Fin.ext e)

theorem good_div_x {P : PolyR n r} (i : Fin n) (h : Signs.Good (X (xVar i) * P)) :
    Signs.Good P := by
  have hw : IsWeightedHomogeneous (columnWeight n r) P (fun _ => 1) := by
    apply weight_of_colRescale
    intro j
    have he := colRescale_of_weight h.weight j 2
    rw [map_mul,aeval_X,show colRescale j 2 (xVar i) = X (xVar i) by
      simp [colRescale,xVar,columnWeight],mul_left_comm (C _)] at he
    exact mul_left_cancel₀ (X_ne_zero _) he
  refine ⟨hw,(pair_iff_collapse hw).mpr ?_⟩
  intro j k hjk
  have he := (pair_iff_collapse h.weight).mp h.pair j k hjk
  rw [map_mul,rename_X] at he
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)

theorem good_poly {F : Family n r D} (h : F ∈ space n r D) : Signs.Good (poly F) :=
  ⟨poly_weight _, (poly_pair_iff F).mpr h⟩

end Word

open Word

theorem invariant_decomp {n r : ℕ} (P : PolyR (n+2) r)
    (hw : IsWeightedHomogeneous (columnWeight (n+2) r) P (fun _ => 1))
    (hp : PairDivisible 1 P) (hs : permuteCols (Equiv.swap (0 : Fin (n+2)) 1) P = P) :
    ∃ A B C : PolyR (n+2) r,
      P = X (xVar 0) * A + X (xVar 1) * B + (X (yVar 1) - X (yVar 0)) * C ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) A (fun _ => 1) ∧ PairDivisible 1 A) ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) B (fun _ => 1) ∧ PairDivisible 1 B) ∧
      (IsWeightedHomogeneous (columnWeight (n+2) r) C (fun _ => 1) ∧ PairDivisible 1 C) := by
  let f (q : VarsR (n+2) r →₀ ℕ) := Finset.univ.sup fun i => q (xVar i)
  let D := P.support.sup f
  have hbound (q) (hq : q ∈ P.support) (i) : q (xVar i) ≤ D :=
    (Finset.le_sup (f := fun j => q (xVar j)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := f) hq)
  obtain ⟨F,hP⟩ := poly_exists hw hbound
  rw [← hP] at hs hp ⊢
  have hF : Fixed F := poly_inj (by rw [poly_refl]; exact hs)
  obtain ⟨A,L,ha,ha',hl,h⟩ := hF.split ((poly_pair_iff F).mp hp)
  obtain ⟨Q,hq⟩ := ha'.poly_dvd
  have hQ : Signs.Good Q := good_div_x 0 (hq ▸ good_poly ha)
  have hR := hQ.perm (Word.flip n)
  have hL := good_poly hl
  refine ⟨Q,permuteCols (Word.flip n) Q,poly L,?_,⟨hQ.weight,hQ.pair⟩,
    ⟨hR.weight,hR.pair⟩,⟨hL.weight,hL.pair⟩⟩
  rw [h,poly_add,poly_add,poly_refl,poly_dy,hq,map_mul,permuteCols_X]
  simp only [xVar,permuteColsVar,flip_zero]

end IsoComm.Chart

