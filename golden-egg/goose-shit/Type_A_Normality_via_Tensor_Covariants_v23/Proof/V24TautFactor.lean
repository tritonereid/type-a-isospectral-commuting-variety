import Proof.V24TautShift

/-!
# A multiplier and its translates

The product of first-coordinate differences kills restriction to any
strictly larger face. Its translates generate the unit ideal, because
at each prime only finitely many scalar shifts collide with a point.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open MvPolynomial

def factor (n : ℕ) (D : Finset (Fin m)) : R n m :=
  ∏ i ∈ Finset.univ \ D, ∏ k : Fin n, (px n i - zx m k)

theorem factor_mem (S : Finset (Fin (count m n))) (h : D ⊆ E) (hne : D ≠ E) :
    inc S (exchange n m (factor n D)) ∈ incidence S E := by
  obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset (show D ⊂ E from lt_of_le_of_ne h hne)
  refine mono S (Finset.singleton_subset_iff.mpr hi) ?_
  rw [single]
  apply (universal_poly S i _).mpr
  intro k
  rw [factor,map_prod,map_prod]
  refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi'⟩) ?_
  rw [map_prod,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

lemma factor_away (P : Ideal (R n m)) [P.IsPrime] (D : Finset (Fin m)) :
    ∃ a : ℂ, shift n D a (factor n D) ∉ P := by
  let q := Ideal.Quotient.mk P
  let c : ℂ →+* R n m ⧸ P := q.comp C
  let bad : Fin m × Fin n → R n m ⧸ P := fun u => q (zx m u.2) - q (px n u.1)
  obtain ⟨a,ha⟩ := ((Set.finite_range bad).preimage c.injective.injOn).exists_notMem
  refine ⟨a,?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q (shift n D a (factor n D)) ≠ 0
  rw [factor,map_prod,map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
  rw [map_prod,map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
  rw [map_sub,shift_px,ite_eq_right (Finset.mem_sdiff.mp hi).2,shift_zx,map_sub,map_add]
  intro h
  apply ha
  refine ⟨(i,k),?_⟩
  exact (sub_eq_iff_eq_add'.mpr (sub_eq_zero.mp h).symm)

theorem factor_unit (I : Ideal (R n m)) (D : Finset (Fin m))
    (h : ∀ a : ℂ, shift n D a (factor n D) ∈ I) : (1 : R n m) ∈ I := by
  by_contra he
  have hn : I ≠ ⊤ := by
    intro hh
    rw [hh] at he
    exact he Submodule.mem_top
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hn
  obtain ⟨a,ha⟩ := factor_away P D
  exact ha (hIP (h a))

theorem unweight {N : Type} [AddCommGroup N] [Module (R n m) N] (D : Finset (Fin m))
    (L : Submodule (R n m) N) (x : N)
    (h : ∀ a : ℂ, shift n D a (factor n D) • x ∈ L) : x ∈ L := by
  let I : Ideal (R n m) := L.comap (LinearMap.toSpanSingleton (R n m) N x)
  have he : (1 : R n m) • x ∈ L := factor_unit I D h
  rwa [one_smul] at he

end IsoComm.V23.Taut
