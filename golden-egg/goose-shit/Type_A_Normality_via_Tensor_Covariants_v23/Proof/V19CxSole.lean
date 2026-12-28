import Proof.V19CxDeflate
import Proof.V19CxProjection
import Proof.V19CxSolveMap

/-!
# The highest cohomology of a single incidence ideal is a quotient of that of the dual transform
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

open Cech Compress

variable {M N : Type} [AddCommGroup M] [Module (K n m) M] [Module (R n m) M]
  [AddCommGroup N] [Module (K n m) N] [Module (R n m) N]
  {X : Cover (R n m) M (count n m)}

theorem Regular.product (h : Regular X) (s : ℕ) : Regular (copies X s) := by
  constructor
  · intro S u hu x hx k
    exact h.smul hu (hx k)
  · intro S T i hi x hx
    choose b hb using fun k => h.clear hi (hx k)
    refine ⟨Finset.univ.sup b,fun k => ?_⟩
    have hle : b k ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ k)
    rw [Pi.smul_apply,← Nat.sub_add_cancel hle,pow_add,mul_smul]
    exact h.smul (pow_mem (den_mem hi T) _) (hb k)

variable [IsScalarTower (R n m) (K n m) M] [IsScalarTower (R n m) (K n m) N]

theorem Regular.kernel (h : Regular X) (f : M →ₗ[K n m] N) : Regular (fiber X f) := by
  constructor
  · intro S u hu x hx
    refine ⟨h.smul hu hx.1,?_⟩
    change f (u • x) = 0
    rw [map_smul,show f x = 0 from hx.2,smul_zero]
  · intro S T i hi x hx
    obtain ⟨k,hk⟩ := h.clear hi hx.1
    refine ⟨k,hk,?_⟩
    change f (_ • x) = 0
    rw [map_smul,show f x = 0 from hx.2,smul_zero]

variable {P : Ideal (R n m)} [P.IsPrime] {d a : ℕ}

lemma single_top (hs : Small P (d+1)) (i : Fin n) (ha : 0 < a) (hd : d ≤ a)
    (he : Subsingleton ((twist m (∅ : Finset (Fin n))).H P.primeCompl a)) :
    Subsingleton ((plain m {i}).H P.primeCompl a) := by
  obtain ⟨s,f,hf,hf'⟩ := Incidence.projection i m
  have hw := (((regular_twist m (∅ : Finset (Fin n))).product s).kernel f).vanish hs
    (Nat.succ_pos a) (Nat.add_le_add_right hd 1)
  apply (solves_iff _ _ (K n m) ha).mp
  exact (((solves_iff _ _ (K n m) ha).mpr he).product s).quotient f
    ((solves_iff _ _ (K n m) (Nat.succ_pos a)).mpr hw) hf hf' ha

end IsoComm.V19.Hilb.Shrink
