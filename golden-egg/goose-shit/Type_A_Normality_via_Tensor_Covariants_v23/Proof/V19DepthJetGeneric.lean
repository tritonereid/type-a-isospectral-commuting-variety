import Proof.V19DepthJetPair

/-! # The generic point of the primary diagonal lies in the overlap -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial
open scoped Polynomial
variable {m : ℕ} (rep : Fin m → Fin m) (D : Finset (Fin m)) (n : ℕ)

def line (n m : ℕ) : R n m →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (fun i : Fin m => if i.val = 1 then 1 else 0)))

lemma line_py (n : ℕ) (i : Fin m) :
    line n m (py n i) = if i.val = 1 then 1 else 0 := aeval_X _ _

lemma closeX_diff_ne {i j : Fin m} (h : i < j) : closeX rep D n (diff n j i) ≠ 0 := by
  let e : Fin m := ⟨1,by omega⟩
  have he : line n m (closeX rep D n (diff n j i)) = 1 := by
    simp only [diff,map_sum,map_mul,closeX_py,line_py]
    rw [Finset.sum_eq_single e]
    · simp [e]
    · intro l _ hl
      have hne : l.val ≠ 1 := fun hh => hl (Fin.ext hh)
      simp [hne]
    · simp
  exact fun hz => by rw [hz,map_zero] at he; exact zero_ne_one he

def generic : R n m →+* K n m := (embed n m).comp (closeX rep D n).toRingHom

lemma generic_jac : generic rep D n (jac n m) ≠ 0 := by
  change embed n m (closeX rep D n (jac n m)) ≠ 0
  rw [ne_eq,embed_zero,jac,map_prod]
  simp only [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    closeX_diff_ne rep D n (Finset.mem_Ioi.mp hj)

lemma generic_test : generic rep D n =
    test (vals (generic rep D n)) (poly (generic rep D n)) := by
  let φ := generic rep D n
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [test_C]
    exact congrArg (embed n m) ((closeX rep D n).commutes c)
  · rintro ((i|i)|(j|j))
    · change φ (zx m i) = test (vals φ) (poly φ) (zx m i)
      rw [test_zx]
      exact congrArg (embed n m) (closeX_zx rep D i)
    · change φ (zy m i) = test (vals φ) (poly φ) (zy m i)
      rw [test_zy]
      exact congrArg (embed n m) (closeX_zy rep D i)
    · exact (test_px (vals φ) (poly φ) j).symm
    · change φ (py n j) = test (vals φ) (poly φ) (py n j)
      rw [test_py,poly,Jet.poly_coeff]

lemma generic_values (hr : ∀ i ∈ D, rep i ∉ D) (i : Fin m) (hi : i ∈ D) :
    vals (generic rep D n) i = vals (generic rep D n) (rep i) := by
  change embed n m (closeX rep D n (px n i)) = embed n m (closeX rep D n (px n (rep i)))
  rw [closeX_px,closeX_px,root_eq rep D hr hi]

end IsoComm.V19.Hilb.Curve
