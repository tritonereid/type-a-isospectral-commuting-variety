import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.Height
import Mathlib.Analysis.Complex.Basic

/-!
# Simultaneous homogeneous parameters over the residue field

Each chart has one coordinate equal to one. We choose a common system of
linear combinations over the infinite constant field. At each step a finite
union of proper linear subspaces corresponds to the minimal primes that
must be avoided. Any prime surviving the new equation has larger height.
-/

noncomputable section
namespace IsoComm.V19.Compress
open scoped Classical

variable {t : ℕ} {A : Fin t → Type} [∀ i, CommRing (A i)] [∀ i, IsNoetherianRing (A i)]
  (f : ∀ i, ℂ →+* A i) (x : ∀ i, Fin t → A i)

def combination (i : Fin t) (c : Fin t → ℂ) : A i := ∑ j, f i (c j) * x i j

def forbidden (i : Fin t) (q : Ideal (A i)) : Submodule ℂ (Fin t → ℂ) where
  carrier := {c | combination f x i c ∈ q}
  zero_mem' := by simp [combination]
  add_mem' := by
    intro c d hc hd
    simp only [Set.mem_ofPred_eq,combination,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
    exact add_mem hc hd
  smul_mem' := by
    intro a c hc
    simp only [Set.mem_ofPred_eq,combination,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,
      ← Finset.mul_sum]
    exact Ideal.mul_mem_left q (f i a) hc

omit [∀ i, IsNoetherianRing (A i)] in
lemma forbidden_ne (hx : ∀ i, x i i = 1) (i : Fin t) (q : Ideal (A i)) (hq : q.IsPrime) :
    forbidden f x i q ≠ ⊤ := by
  intro he
  let c : Fin t → ℂ := fun j => if j = i then 1 else 0
  have hm : c ∈ forbidden f x i q := he.symm ▸ Submodule.mem_top
  change combination f x i c ∈ q at hm
  apply hq.one_notMem
  simpa [combination,c,hx] using hm

lemma avoid_minimal (hx : ∀ i, x i i = 1) (I : ∀ i, Ideal (A i)) :
    ∃ c : Fin t → ℂ, ∀ i, ∀ q ∈ (I i).minimalPrimes, combination f x i c ∉ q := by
  have hfi : ∀ i, Finite (I i).minimalPrimes :=
    fun i => (I i).finite_minimalPrimes_of_isNoetherianRing
  let L := Σ i, (I i).minimalPrimes
  let := Fintype.ofFinite L
  let p : L → Submodule ℂ (Fin t → ℂ) := fun y => forbidden f x y.1 y.2.1
  have hne (y : L) : p y ≠ ⊤ := forbidden_ne f x hx y.1 _ y.2.2.1.1
  obtain ⟨c,_,hc⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hne
      (by rw [ENat.card_eq_top_of_infinite]; exact WithTop.coe_lt_top _))
  refine ⟨c,fun i q hq h => hc ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨i,q,hq⟩,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,h⟩⟩

def equations {r : ℕ} (c : Fin r → Fin t → ℂ) (i : Fin t) : Ideal (A i) :=
  Ideal.span (Set.range fun k => combination f x i (c k))

omit [∀ i, IsNoetherianRing (A i)] in
lemma equations_le {r : ℕ} {c : Fin r → Fin t → ℂ} {i : Fin t} {q : Ideal (A i)} :
    equations f x c i ≤ q ↔ ∀ k, combination f x i (c k) ∈ q := by
  rw [equations,Ideal.span_le,Set.range_subset_iff]
  rfl

lemma parameters_height (hx : ∀ i, x i i = 1) (r : ℕ) :
    ∃ c : Fin r → Fin t → ℂ, ∀ i, ∀ q : Ideal (A i), q.IsPrime →
      equations f x c i ≤ q → r ≤ q.height := by
  induction r with
  | zero => exact ⟨Fin.elim0,fun _ _ _ _ => by simp⟩
  | succ r ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨b,hb⟩ := avoid_minimal f x hx (equations f x c)
    refine ⟨Fin.cons b c,fun i q hq he => ?_⟩
    have hu := (equations_le f x).mp he
    have hle : equations f x c i ≤ q :=
      (equations_le f x).mpr fun k => by simpa only [Fin.cons_succ] using hu k.succ
    obtain ⟨p,hp,hpq⟩ := Ideal.exists_minimalPrimes_le hle
    have hpi : p.IsPrime := hp.1.1
    have hlt : p < q := lt_of_le_not_ge hpq fun h => hb i p hp
      (h (by simpa only [Fin.cons_zero] using hu 0))
    rw [Nat.cast_succ]
    exact (add_le_add_left (hc i p hpi hp.1.2) _).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

theorem parameters (hx : ∀ i, x i i = 1) (d : ℕ) (hd : ∀ i, ringKrullDim (A i) ≤ d) :
    ∃ c : Fin (d+1) → Fin t → ℂ, ∀ i, equations f x c i = ⊤ := by
  obtain ⟨c,hc⟩ := parameters_height f x hx (d+1)
  refine ⟨c,fun i => ?_⟩
  by_contra h
  obtain ⟨q,hq,hq'⟩ := Ideal.exists_le_maximal _ h
  have hq₁ : q.IsPrime := hq.isPrime
  have hle := (Ideal.height_le_ringKrullDim_of_isPrime (I := q)).trans (hd i)
  rw [← WithBot.coe_natCast,WithBot.coe_le_coe] at hle
  have hn := (hc i q hq₁ hq').trans hle
  exact Nat.not_succ_le_self d (by exact_mod_cast hn)

end IsoComm.V19.Compress
