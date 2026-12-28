import Proof.V19CxClear
import Proof.V19CxVanish

/-!
# Affine contractions for a smaller set of homogeneous coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

open Cech Compress

/-- The row indexed by i is divisible on chart i by prescribed powers of every
ratio. Its entries add up to one, and the common rank bound shortens the cover. -/
def Small (P : Ideal (R n m)) [P.IsPrime] (r : ℕ) : Prop :=
  ∀ N : ℕ, ∃ W : Weights (count n m) (K n m),
    (∀ i, ∑ j, W i j = 1) ∧ RankBound W r ∧
    ∀ i j, ∃ b ∈ P.primeCompl, ∃ u ∈ ordered n m {i},
      embed n m b * W i j = u * rat i j ^ N

variable {M : Type} [AddCommGroup M] [Module (K n m) M] [Module (R n m) M]
  {X : Cover (R n m) M (count n m)}

lemma Regular.uniform (h : Regular X) (F : Rows (count n m) M)
    (hf : ∀ T, F T ∈ X.sec T) : ∃ N : ℕ, ∀ (S T : Finset (Fin (count n m))) i, i ∈ S →
    den i S T ^ N • F T ∈ X.sec S := by
  have he : ∀ (S T : Finset (Fin (count n m))) i, i ∈ S →
      ∃ k : ℕ, den i S T ^ k • F T ∈ X.sec S := fun S T i hi => h.clear hi (hf T)
  choose! k hk using he
  let N := Finset.univ.sup fun S => Finset.univ.sup fun T => Finset.univ.sup (k S T)
  refine ⟨N,fun S T i hi => ?_⟩
  have hle : k S T i ≤ N :=
    (Finset.le_sup (f := k S T) (Finset.mem_univ i)).trans <|
      (Finset.le_sup (f := fun T => Finset.univ.sup (k S T)) (Finset.mem_univ T)).trans <|
        Finset.le_sup (f := fun S => Finset.univ.sup fun T => Finset.univ.sup (k S T))
          (Finset.mem_univ S)
  rw [← Nat.sub_add_cancel hle,pow_add,mul_smul]
  exact h.smul (pow_mem (den_mem hi T) _) (hk S T i hi)

variable [IsScalarTower (R n m) (K n m) M] {P : Ideal (R n m)} [P.IsPrime] {r : ℕ}

lemma Regular.smul_local (h : Regular X) {v w : K n m} {x : M}
    {b : R n m} (hb : b ∈ P.primeCompl) {u : K n m} (hu : u ∈ ordered n m S)
    (he : embed n m b * v = u * w) (hx : w • x ∈ localSec X P S) :
    v • x ∈ localSec X P S := by
  obtain ⟨a,ha,ha'⟩ := (mem_localSec X).mp hx
  refine (mem_localSec X).mpr ⟨a*b,P.primeCompl.mul_mem ha hb,?_⟩
  rw [mul_smul,← IsScalarTower.algebraMap_smul (K n m) b,← mul_smul,he,mul_smul,
    ← IsScalarTower.algebraMap_smul (K n m) a,smul_comm,IsScalarTower.algebraMap_smul]
  exact h.smul hu ha'

theorem Regular.compressible (h : Regular X) (hs : Small P r) :
    Compressible X P (K n m) r := by
  intro F hf
  obtain ⟨N,hN⟩ := h.uniform F hf
  obtain ⟨W,hw,hr,hu⟩ := hs N
  refine ⟨W,hw,hr,fun S hS => ?_⟩
  obtain ⟨i,hi⟩ := hS
  let q : Fin (count n m) → K n m := fun j => (if j ∈ S then 1 else rat i j) ^ N
  have ready : Ready (localSec X P S) q F := by
    intro T
    unfold q
    rw [Finset.prod_pow]
    exact of_sec X (hN S T i hi)
  refine hom_mem _ q W ready S (fun j hj => by simp [q,hj]) ?_
  intro k hk j x hx
  obtain ⟨b,hb,u,huk,he⟩ := hu k j
  have hus := ordered_mono (Finset.singleton_subset_iff.mpr hk) huk
  by_cases hj : j ∈ S
  · refine h.smul_local hb (mul_mem hus (pow_mem (rat_mem hk j) N)) ?_ hx
    simp [q,hj,he]
  · refine h.smul_local hb (mul_mem hus (pow_mem (rat_mem hk i) N)) ?_ hx
    simp only [q,ite_eq_right hj,he,mul_assoc,← mul_pow,rat_rat]

theorem Regular.vanish (h : Regular X) (hs : Small P r) {a : ℕ} (ha : 0 < a) (hr : r ≤ a) :
    Subsingleton (X.H P.primeCompl a) := by
  have : CharZero (K n m) := ⟨fun a b hab => Nat.cast_injective (R := R n m)
    (embed_inj n m (by rw [map_natCast,map_natCast]; exact hab))⟩
  exact Compress.vanishing X P (K n m) (h.compressible hs) ha hr

end IsoComm.V19.Hilb.Shrink
