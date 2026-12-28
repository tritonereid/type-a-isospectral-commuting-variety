import Proof.Segre
import Proof.Trace

/-!
# Theorem 1.1 in rank two

Let the columns of the frame be (s,t) and (p,q), and let Δ = sq − tp. For
each list of eigenvalues use (m + Δd, m) as parameters. The corresponding
matrix is m times the identity plus d times the first column multiplied by
the row (q,−p). Thus the entries and ordered eigenvalues generate precisely
the two shifts and the eight products of one entry from each of the column
pairs and the pair of differences. The Segre subring computed in
`Proof.Segre` is therefore the reduced coordinate ring.
-/

noncomputable section
open Matrix MvPolynomial
namespace IsoComm.RankTwo

def sparsify (g : GL (Fin 2) ℂ) (a : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![a 1 + g.val.det * a 0, a 1]

theorem sparsify_surj (g : GL (Fin 2) ℂ) : Function.Surjective (sparsify g) := by
  intro a
  refine ⟨![(a 0 - a 1) / g.val.det, a 1], ?_⟩
  funext i
  fin_cases i
  · change a 1 + g.val.det * ((a 0 - a 1) / g.val.det) = a 0
    rw [mul_div_cancel₀ _ (det_ne g), add_sub_cancel]
  · rfl

def frame (p : Param 2) : Param 2 := (p.1, sparsify p.1 p.2.1, sparsify p.1 p.2.2)

lemma frame_surj : Function.Surjective frame := by
  rintro ⟨g,a,b⟩
  obtain ⟨u,rfl⟩ := sparsify_surj g a
  obtain ⟨v,rfl⟩ := sparsify_surj g b
  exact ⟨(g,u,v), rfl⟩

def pull : (Param 2 → ℂ) →ₐ[ℂ] (Param 2 → ℂ) :=
  AlgHom.pi fun p => Pi.evalAlgHom ℂ (fun _ : Param 2 => ℂ) (frame p)

@[simp] theorem pull_apply (f : Param 2 → ℂ) (p : Param 2) : pull f p = f (frame p) := rfl

lemma pull_inj : Function.Injective pull := by
  intro f g h
  funext p
  obtain ⟨p,rfl⟩ := frame_surj p
  exact congrFun h p

def evaluate : Poly 2 →ₐ[ℂ] (Param 2 → ℂ) :=
  AlgHom.pi fun p => aeval (sample p)

@[simp] theorem evaluate_apply (f : Poly 2) (p : Param 2) :
    evaluate f p = MvPolynomial.eval (sample p) f := by
  change aeval (sample p) f = _
  rw [aeval_eq_eval]

lemma evaluate_inj : Function.Injective evaluate := by
  intro f g h
  apply Chart.ext
  intro p
  rw [← evaluate_apply, ← evaluate_apply, h]

/-- The column-wise formula requiring only one use of the adjugate. -/
private lemma sparse_conjugate (g : GL (Fin 2) ℂ) (a : Fin 2 → ℂ) (i j : Fin 2) :
    (g.val * diagonal (sparsify g a) * (g⁻¹).val) i j =
      a 1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      g.val i 0 * g.val.adjugate 0 j * a 0 := by
  have hu := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j) g.mul_inv
  change (g.val * (g⁻¹).val) i j = _ at hu
  rw [← hu, Chart.adj, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  change g.val i 0 * (a 1 + g.val.det * a 0) * (g⁻¹).val 0 j +
    g.val i 1 * a 1 * (g⁻¹).val 1 j = _
  ring

def coords (k : Fin 2) (p : Param 2) := if k = 0 then p.2.1 else p.2.2
def matrix (k : Fin 2) (p : Param 2) := if k = 0 then x p else y p

def eigen (k i : Fin 2) : Param 2 → ℂ := fun p => coords k (frame p) i
def entry (k i j : Fin 2) : Param 2 → ℂ := fun p => matrix k (frame p) i j
def m (k : Fin 2) := evaluate (X (shift k))
def prod3 (i j k : Fin 2) := evaluate (triple i j k)

lemma m_apply (k : Fin 2) (p : Param 2) : m k p = coords k p 1 := by
  rw [m, evaluate_apply, eval_X]
  fin_cases k <;> rfl

lemma prod3_apply (i j k : Fin 2) (p : Param 2) :
    prod3 i j k p = p.1.val i 0 * p.1.val j 1 * coords k p 0 := by
  rw [prod3, evaluate_apply, triple, map_mul, map_mul, eval_X, eval_X, eval_X]
  fin_cases k <;> rfl

lemma eigen_one (k : Fin 2) : eigen k 1 = m k := by
  funext p
  rw [m_apply]
  fin_cases k <;> rfl

lemma eigen_zero (k : Fin 2) :
    eigen k 0 = m k + (prod3 0 1 k - prod3 1 0 k) := by
  funext p
  have h : eigen k 0 p = coords k p 1 + p.1.val.det * coords k p 0 := by
    fin_cases k <;> rfl
  rw [h, Pi.add_apply, Pi.sub_apply, m_apply, prod3_apply, prod3_apply, Matrix.det_fin_two]
  ring

lemma entry_apply (k i j : Fin 2) (p : Param 2) :
    entry k i j p =
      coords k p 1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
      p.1.val i 0 * p.1.val.adjugate 0 j * coords k p 0 := by
  rw [← sparse_conjugate]
  fin_cases k <;> rfl

def ident (i j : Fin 2) : ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) i j

private lemma adj00 (g : GL (Fin 2) ℂ) : g.val.adjugate 0 0 = g.val 1 1 := by
  rw [Matrix.adjugate_fin_two]
  rfl

private lemma adj01 (g : GL (Fin 2) ℂ) : g.val.adjugate 0 1 = -g.val 0 1 := by
  rw [Matrix.adjugate_fin_two]
  rfl

lemma entry_zero (k i : Fin 2) :
    entry k i 0 = ident i 0 • m k + prod3 i 1 k := by
  funext p
  rw [entry_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m_apply, prod3_apply,
    adj00, ident]
  ring

lemma entry_one (k i : Fin 2) :
    entry k i 1 = ident i 1 • m k - prod3 i 0 k := by
  funext p
  rw [entry_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m_apply, prod3_apply,
    adj01, ident]
  ring

private lemma eigen_mem (k i : Fin 2) : eigen k i ∈ (Coord 2).map pull := by
  fin_cases k
  · exact Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin (.inr (.inr (.inl ⟨i, rfl⟩))),rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin (.inr (.inr (.inr ⟨i, rfl⟩))),rfl⟩

private lemma entry_mem (k i j : Fin 2) : entry k i j ∈ (Coord 2).map pull := by
  fin_cases k
  · exact Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin (.inl ⟨i, j, rfl⟩), rfl⟩
  · exact Subalgebra.mem_map.mpr ⟨_, Algebra.subset_adjoin (.inr (.inl ⟨i, j, rfl⟩)),rfl⟩

private lemma m_mem (k : Fin 2) : m k ∈ segre.map evaluate :=
  Subalgebra.mem_map.mpr ⟨_, shift_mem k, rfl⟩

private lemma prod3_mem (i j k : Fin 2) : prod3 i j k ∈ segre.map evaluate :=
  Subalgebra.mem_map.mpr ⟨_, triple_mem i j k, rfl⟩

private lemma eigen_mem_segre (k i : Fin 2) : eigen k i ∈ segre.map evaluate := by
  fin_cases i
  · change eigen k 0 ∈ _
    rw [eigen_zero]
    exact (segre.map evaluate).add_mem (m_mem k)
      ((segre.map evaluate).sub_mem (prod3_mem 0 1 k) (prod3_mem 1 0 k))
  · exact eigen_one k ▸ m_mem k

private lemma entry_mem_segre (k i j : Fin 2) : entry k i j ∈ segre.map evaluate := by
  fin_cases j
  · change entry k i 0 ∈ _
    rw [entry_zero]
    exact (segre.map evaluate).add_mem ((segre.map evaluate).smul_mem (m_mem k) _)
      (prod3_mem i 1 k)
  · change entry k i 1 ∈ _
    rw [entry_one]
    exact (segre.map evaluate).sub_mem ((segre.map evaluate).smul_mem (m_mem k) _)
      (prod3_mem i 0 k)

theorem image_le : (Coord 2).map pull ≤ segre.map evaluate := by
  apply Subalgebra.map_le.mpr
  apply Algebra.adjoin_le
  intro f hf
  change pull f ∈ segre.map evaluate
  rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact entry_mem_segre 0 i j
  · exact entry_mem_segre 1 i j
  · exact eigen_mem_segre 0 i
  · exact eigen_mem_segre 1 i

theorem le_image : segre.map evaluate ≤ (Coord 2).map pull := by
  have hm (k : Fin 2) : m k ∈ (Coord 2).map pull := by
    rw [← eigen_one]
    exact eigen_mem k 1
  apply Subalgebra.map_le.mpr
  apply Algebra.adjoin_le
  intro f hf
  change evaluate f ∈ (Coord 2).map pull
  rcases hf with ⟨i,rfl⟩ | ⟨i,j,k,rfl⟩
  · exact hm i
  · fin_cases j
    · change prod3 i 0 k ∈ _
      have h := ((Coord 2).map pull).sub_mem
        (((Coord 2).map pull).smul_mem (hm k) (ident i 1)) (entry_mem k i 1)
      rwa [entry_one, sub_sub_cancel] at h
    · change prod3 i 1 k ∈ _
      have h := ((Coord 2).map pull).sub_mem (entry_mem k i 0)
        (((Coord 2).map pull).smul_mem (hm k) (ident i 0))
      rwa [entry_zero, add_sub_cancel_left] at h

/-- Explicit Segre-coordinate presentation of the rank-two ring. -/
def coordEquiv : Coord 2 ≃ₐ[ℂ] segre :=
  (((Coord 2).equivMapOfInjective pull pull_inj).trans
    (Subalgebra.equivOfEq _ _ (le_antisymm image_le le_image))).trans
      (segre.equivMapOfInjective evaluate evaluate_inj).symm

end IsoComm.RankTwo

namespace IsoComm

theorem normal_two : IsIntegrallyClosed (Coord 2) := by
  have : IsIntegrallyClosed RankTwo.segre := RankTwo.normal_segre
  exact IsIntegrallyClosed.of_equiv RankTwo.coordEquiv.symm.toRingEquiv

theorem normalSL_two : IsIntegrallyClosed (CoordSL 2) := by
  have := normal_two
  exact normalSL_of_normal (by decide)

end IsoComm
