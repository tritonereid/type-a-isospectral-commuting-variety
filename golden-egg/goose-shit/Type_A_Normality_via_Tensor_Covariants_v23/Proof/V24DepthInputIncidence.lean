import Proof.V24DepthInputCharts
import Proof.V24DepthInputProducts
import Proof.V19DepthOpen

/-!
# Which factors remain at an ordered point?

At any prime in an ordered chart the universal ideal is proper exactly
when the marked point agrees with one of the ordered labels. This uses
both coordinates simultaneously, even when some coordinates repeat.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}

variable (Q : Ideal (U S))

lemma residue_test (i : Fin n) (k : Fin m) :
    (PrimeStratum (Q.under (R n m))).z i = (PrimeStratum (Q.under (R n m))).p k ↔
      Ideal.Quotient.mk Q (Xe S i) = Ideal.Quotient.mk Q (xp S k) ∧
      Ideal.Quotient.mk Q (Ye S i) = Ideal.Quotient.mk Q (yp S k) := by
  rw [Prod.ext_iff]
  change (Ideal.Quotient.mk (Q.under (R n m)) (zx m i) =
      Ideal.Quotient.mk _ (px n k) ∧ Ideal.Quotient.mk _ (zy m i) = Ideal.Quotient.mk _ (py n k)) ↔ _
  simp only [Ideal.Quotient.eq, Ideal.under_def, Ideal.mem_comap, map_sub]
  rfl

lemma residue_eval (i : Fin n) (k : Fin m)
    (h : (PrimeStratum (Q.under (R n m))).z i = (PrimeStratum (Q.under (R n m))).p k)
    (x : U S) :
    Ideal.Quotient.mk Q (evalZ S i k x) = Ideal.Quotient.mk Q x := by
  obtain ⟨hx,hy⟩ := (residue_test Q i k).mp h
  induction Expanded.all i x with
  | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
  | atom p q x _ hi =>
    have hu : evalZ S i k (zpow S i p q) = xp S k ^ p * yp S k ^ q := by
      rw [zpow,map_mul,map_pow,map_pow,evalZ,setZ_Xe,setZ_Ye]
      rfl
    rw [map_mul (evalZ S i k),show evalZ S i k x = x from hi _ _,hu]
    simp only [zpow,map_mul, map_pow, hx, hy]

variable [Q.IsPrime]

theorem incidence_iff (i : Fin n) :
    universal S i ≤ Q ↔ ∃ k, (PrimeStratum (Q.under (R n m))).z i =
      (PrimeStratum (Q.under (R n m))).p k := by
  constructor
  · intro h
    by_contra! hn
    have he (k : Fin m) : ∃ f : U S, evalZ S i k f = 0 ∧ f ∉ Q := by
      have hk := mt (residue_test Q i k).mpr (hn k)
      simp only [Ideal.Quotient.eq] at hk
      by_cases h₁ : Xe S i - xp S k ∈ Q
      · refine ⟨Ye S i - yp S k,?_,fun h₂ => hk ⟨h₁,h₂⟩⟩
        rw [map_sub,show evalZ S i k (yp S k) = yp S k from base_yp S k _,
          evalZ,setZ_Ye,yp,sub_self]
      · refine ⟨Xe S i - xp S k,?_,h₁⟩
        rw [map_sub,show evalZ S i k (xp S k) = xp S k from base_xp S k _,
          evalZ,setZ_Xe,xp,sub_self]
    choose f hf hnQ using he
    have hm : ∏ k, f k ∈ universal S i := by
      apply (mem_universal _ i).mpr
      intro k
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (hf k)
    obtain ⟨k,_,hk⟩ := Ideal.IsPrime.prod_mem_iff.mp (h hm)
    exact hnQ k hk
  · rintro ⟨k,hk⟩ x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← residue_eval Q i k hk x, (mem_universal x i).mp hx k, map_zero]

abbrev underPoint (Q : Ideal (U S)) [Q.IsPrime] : PrimeSpectrum (R n m) :=
  ⟨Q.under (R n m),inferInstance⟩

variable {α : Type} [DecidableEq α] (s : Stratum n m α)
  (hq : underPoint Q ∈ s.locus)
include hq

lemma active_iff (i : Fin n) : i ∈ s.swap.hits ↔ universal S i ≤ Q := by
  rw [s.swap.mem_hits, incidence_iff]
  exact exists_congr fun k => eq_comm.trans (((s.mem_locus _).mp hq (.inl i) (.inr k)).symm)

theorem proper_iff (i : Fin n) :
    atPoint Q (universal S i) ≠ ⊤ ↔ ∃ k, s.z i = s.p k := by
  rw [proper_at_iff, ← active_iff Q s hq, s.swap.mem_hits]
  exact exists_congr fun _ => eq_comm

theorem ordered_product_bound (hS : S.Nonempty) (J : Finset (Fin n)) :
    HasProjectiveDimensionLE
      (ModuleCat.of (Localization.AtPrime Q) (atPoint Q (idealProduct S J)))
      (J ∩ s.swap.hits).card :=
  localized_product_bound (universal S) J Q (External.ordered_independent hS)
    (fun i => (ordered_ideal hS i).bound) _ (active_iff Q s hq)

end IsoComm.V23.DepthInput
