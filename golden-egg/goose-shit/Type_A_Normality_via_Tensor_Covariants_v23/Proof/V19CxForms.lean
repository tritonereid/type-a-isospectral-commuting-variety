import Proof.V19CxValuate

/-!
# From a homogeneous system on the closed fiber to equations over the local base
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

open Compress

def constants (i : Fin (count n m)) : ℂ →+* chart i :=
  (algebraMap (R n m) _).comp (algebraMap ℂ (R n m))

def coordinates (n m N : ℕ) (i j : Fin (count n m)) : chart i := coord i j ^ N

abbrev form (N : ℕ) (i : Fin (count n m)) (c : Fin (count n m) → ℂ) : chart i :=
  combination (A := fun i : Fin (count n m) => chart i) (@constants n m) (coordinates n m N) i c

lemma form_transition {L : Type} [Field L] (f : chart i →+* L) (g : chart j →+* L)
    (hb : ∀ p : R n m, g (algebraMap (R n m) _ p) = f (algebraMap (R n m) _ p))
    (hc : ∀ k, g (coord j k) = f (coord i k) / f (coord i j)) (N : ℕ)
    (c : Fin (count n m) → ℂ) :
    g (form N j c) = f (form N i c) / f (coord i j) ^ N := by
  simp only [form,combination,constants,coordinates,RingHom.comp_apply,map_sum,map_pow,
    map_mul,hb,hc,div_pow]
  simp only [div_eq_mul_inv,Finset.sum_mul,mul_assoc]

variable (P : Ideal (R n m)) [P.IsPrime] {d r : ℕ}

def Good (N : ℕ) (c : Fin r → Fin (count n m) → ℂ) : Prop :=
  ∀ i : Fin (count n m), ∀ q : Ideal (chart i), q.IsPrime → P = Ideal.under (R n m) q →
    ¬ ∀ k, form N i (c k) ∈ q

lemma chart_finite (i : Fin (count n m)) : Algebra.FiniteType (R n m) (chart i) := by
  unfold chart ordered
  apply Algebra.FiniteType.adjoin_of_finite
  refine (Set.finite_range (fun b => ratio b (index n m i))).subset ?_
  rintro x ⟨j,hj,b,rfl⟩
  rw [Finset.mem_singleton.mp hj]
  exact Set.mem_range_self b

lemma exists_good (N : ℕ) (hd : ∀ i : Fin (count n m), ringKrullDim (P.Fiber (chart i)) ≤ d) :
    ∃ c : Fin (d+1) → Fin (count n m) → ℂ, Good P N c := by
  have : ∀ i : Fin (count n m), Algebra.FiniteType (R n m) (chart i) :=
    fun i => chart_finite i
  exact parameters_over (B := fun i : Fin (count n m) => chart i) P (@constants n m) (coordinates n m N) (fun i => by simp [coordinates]) d hd

lemma good_local {N : ℕ} {c : Fin r → Fin (count n m) → ℂ} (h : Good P N c)
    (i : Fin (count n m)) :
    ∃ b ∈ P.primeCompl, ∃ a : Fin r → chart i,
      ∑ k, a k * form N i (c k) = algebraMap (R n m) _ b := by
  let I := equations (A := fun i : Fin (count n m) => chart i) (@constants n m) (coordinates n m N) c i
  suffices ¬ I.comap (algebraMap (R n m) _) ≤ P by
    obtain ⟨b,hb,hb'⟩ := Set.not_subset.mp this
    exact ⟨b,hb',Ideal.mem_span_range_iff_exists_fun.mp hb⟩
  intro hle
  obtain ⟨Q,hQ,hQ',hu⟩ := Ideal.exists_ideal_comap_le_prime P I hle
  let f := algebraMap (chart i) Q.ResidueField
  have hf (b : R n m) (hb : b ∈ P.primeCompl) :
      f (algebraMap (R n m) _ b) ≠ 0 :=
    fun hz => hb (hu ((Ideal.algebraMap_residueField_eq_zero (I := Q)).mp hz))
  obtain ⟨j,g,q,hq,he,hg,hb,hc⟩ := specialize P f hf
  apply h j q hq he
  intro k
  apply hg
  have hz : f (form N i (c k)) = 0 :=
    Ideal.algebraMap_residueField_eq_zero.mpr ((equations_le (A := fun i : Fin (count n m) => chart i) (@constants n m) (coordinates n m N) (c := c) (i := i)).mp hQ k)
  rw [form_transition f g hb hc,hz,zero_div]

theorem coefficients (N : ℕ) (hd : ∀ i : Fin (count n m), ringKrullDim (P.Fiber (chart i)) ≤ d) :
    ∃ (c : Fin (d+1) → Fin (count n m) → ℂ) (b : Fin (count n m) → R n m)
      (a : ∀ i : Fin (count n m), Fin (d+1) → chart i),
      (∀ i, b i ∈ P.primeCompl) ∧ ∀ i,
        ∑ k, a i k * form N i (c k) = algebraMap (R n m) _ (b i) := by
  obtain ⟨c,hc⟩ := exists_good P N hd
  choose b hb a ha using good_local P hc
  exact ⟨c,b,a,hb,ha⟩

end IsoComm.V19.Hilb.Shrink
