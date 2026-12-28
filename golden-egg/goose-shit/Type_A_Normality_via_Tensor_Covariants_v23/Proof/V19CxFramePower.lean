import Proof.V19CxFrameIdeal
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.PowerBasis

/-!
# A uniform monomial bound for finite free families
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


theorem power_span [Nontrivial T] [Algebra T B] [Module.Finite T B] [Module.Free T B]
    (x : B) (d : ℕ) (h : Module.finrank T B = m) :
    x ^ d ∈ Submodule.span T (Set.range fun i : Fin m => x ^ i.val) := by
  let L := Algebra.lmul T B x
  apply PowerBasis.mem_span_pow'.mpr
  refine ⟨Polynomial.X ^ d %ₘ L.charpoly,?_,?_⟩
  · apply lt_of_lt_of_eq (Polynomial.degree_modByMonic_lt _ L.charpoly_monic)
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero L.charpoly_monic),
      L.charpoly_natDegree,h]
  · rw [Polynomial.aeval_modByMonic_eq_self_of_root
      (show Polynomial.aeval x L.charpoly = 0 from Algebra.aeval_self_charpoly_lmul x),
      map_pow,Polynomial.aeval_X]

theorem product_span [Nontrivial T] [Algebra T B] [Module.Finite T B] [Module.Free T B]
    (x y : B) (p q : ℕ) (h : Module.finrank T B = m) :
    x ^ p * y ^ q ∈ Submodule.span T
      (Set.range fun i : Fin m × Fin m => x ^ i.1.val * y ^ i.2.val) := by
  let I := Submodule.span T (Set.range fun i : Fin m × Fin m => x ^ i.1.val * y ^ i.2.val)
  have hi (i : Fin m) : x ^ i.val * y ^ q ∈ I := by
    refine Submodule.span_induction (p :=  fun z _ => x ^ i.val * z ∈ I) ?_ ?_ ?_ ?_ (power_span y q h)
    · rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨(i,j),rfl⟩
    · rw [mul_zero]; exact I.zero_mem
    · intro u v _ _ hu hv
      rw [mul_add]; exact I.add_mem hu hv
    · intro r v _ hv
      rw [mul_smul_comm]; exact I.smul_mem _ hv
  change _ ∈ I
  refine Submodule.span_induction (p :=  fun z _ => z * y ^ q ∈ I) ?_ ?_ ?_ ?_ (power_span x p h)
  · rintro _ ⟨i,rfl⟩
    exact hi i
  · rw [zero_mul]; exact I.zero_mem
  · intro u v _ _ hu hv
    rw [add_mul]; exact I.add_mem hu hv
  · intro r v _ hv
    rw [smul_mul_assoc]; exact I.smul_mem _ hv

def grid (m : ℕ) (I : Ideal (Plane T)) (j : Fin m × Fin m) : Plane T ⧸ I :=
  Ideal.Quotient.mk I (mon j.1.val j.2.val)

theorem grid_span [Nontrivial T] (I : Ideal (Plane T))
    [Module.Finite T (Plane T ⧸ I)] [Module.Free T (Plane T ⧸ I)]
    (h : Module.finrank T (Plane T ⧸ I) = m) :
    Submodule.span T (Set.range (grid m I)) = ⊤ := by
  let π := Ideal.Quotient.mkₐ T I
  let P := Submodule.span T (Set.range (grid m I))
  have he : grid m I = fun j : Fin m × Fin m => π (X 0) ^ j.1.val * π (X 1) ^ j.2.val := by
    funext j
    change π (mon _ _) = _
    rw [mon,map_mul,map_pow,map_pow]
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective T I z
  change π f ∈ P
  induction f using plane_induction with
  | h p q =>
    rw [mon,map_mul,map_pow,map_pow]
    unfold P
    rw [he]
    exact product_span _ _ _ _ h
  | a f g hf hg => rw [map_add]; exact P.add_mem hf hg
  | s r f hf => rw [map_smul]; exact P.smul_mem _ hf

end IsoComm.V19.Hilb.Frame

