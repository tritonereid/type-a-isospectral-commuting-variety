import Proof.V19CxTwistSingle

/-!
# Acyclicity of the unmarked dual transform
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock Compress Incidence Coloring Procesi

variable (rep : Fin m → Fin m) (D : Finset (Fin m))
  {f : Fin (count n m) → Op n m}

lemma op_correction (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (h : ∀ i ∈ D, ComesFrom (twist m (∅ : Finset (Fin n))) (diffs n rep D)
      (dx n rep i • f)) :
    ∃ F : Raw n m, ∀ i ∈ D, Records rep D (dx n rep i • f) (dx n rep i • F) := by
  have hw (i : Fin m) : ∃ p, i ∈ D → Records rep D (dx n rep i • f) p := by
    by_cases hi : i ∈ D
    · obtain ⟨p,hp⟩ := (records_iff rep D _).mp (h i hi)
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun hi' => (hi hi').elim⟩
  choose g hg using hw
  have he (σ : Orderings m) (i : Fin m) (hi : i ∈ D) (j : Fin m) (hj : j ∈ D) :
      dx n rep i * cut rep D n (g j σ) = dx n rep j * cut rep D n (g i σ) := by
    have h1 := (hg j hj).smul (dx n rep i)
    have h2 := (hg i hi).smul (dx n rep j)
    rw [smul_comm] at h2
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul,cut_dx] using h1.unique h2 hr σ
  have hs (σ : Orderings m) (i : Fin m) (hi : D = {i}) : closeBoth rep D n (g i σ) = 0 := by
    have hi' : i ∈ D := by simp [hi]
    have hn : i ≠ rep i := fun e => hr i hi' (e ▸ hi')
    subst D
    exact single_test rep i hn hf (hg i hi') σ
  choose F hF using fun σ => solve_relations rep D hd hr (fun i => g i σ) (he σ) (hs σ)
  refine ⟨F,fun i hi => (hg i hi).congr hr fun σ => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,map_mul,cut_dx,hF σ i hi]

lemma opPart_of_tests (hS : S.Nonempty) {F : Op n m} (hF : F ∈ operators S ∅)
    (h : ∀ q, applyOp F (embed n m q) ∈ part rep D S) :
    F ∈ opPart rep D S := by
  let z : operators S ∅ := ⟨F,hF⟩
  have he : tests S ∅ z ∈ red (diffs n rep D) (Gen n m → sections S ∅) := by
    apply (red_pi _ _).mpr
    intro t
    exact (red_sub _ (tests S ∅ z t)).mpr (h (generator n m t))
  have ht := map_red (retractTests hS ∅) he
  rw [← LinearMap.comp_apply,retract_tests,LinearMap.id_apply] at ht
  exact (red_sub _ z).mp ht

lemma op_vanish (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (hx : ∀ i ∈ D, ∀ a, dx n rep i • f a ∈ opPart rep D {a}) :
    ∀ a, f a ∈ opPart rep D {a} := by
  intro a
  apply opPart_of_tests rep D (Finset.singleton_nonempty a) (hf.1 a)
  intro q
  have hg : ∀ T, ∀ F ∈ operators (n:=n) (m:=m) T ∅, moment (embed n m q) F ∈ sections T ∅ :=
    fun _ _ h => mem_ops.mp h _
  apply vanish_all rep D hd hr (hf.map (moment (embed n m q)) hg) _ a
  intro i hi b
  rw [← map_smul]
  exact map_reduction _ (hg _) (hx i hi b)

theorem twist_noClass (n m : ℕ) : NoClass (twist m (∅ : Finset (Fin n))) := by
  intro rep D hd hr f hf h
  obtain ⟨p,hp⟩ := op_correction rep D hd hr hf h
  let g : globs (twist m (∅ : Finset (Fin n))) :=
    ⟨offer n m p,fun _ hs => offer_mem p hs⟩
  refine ⟨g,op_vanish rep D hd hr (hf.correct g) ?_⟩
  intro i hi a
  have ht := hp i hi a
  rw [Pi.smul_apply,map_smul] at ht
  rw [smul_sub]
  exact ht

theorem twist_acyclic (n m : ℕ) :
    ∀ a, (augment (twist m (∅ : Finset (Fin n))) (K n m)).Exact [] a :=
  twist_acyclic_of_noClass _ (twist_noClass n m)

theorem twist_empty (P : Ideal (R n m)) [P.IsPrime] (a : ℕ) (ha : 0 < a) :
    Subsingleton ((twist m (∅ : Finset (Fin n))).H P.primeCompl a) :=
  Bock.subsingleton _ (K n m) P a ha (twist_acyclic n m a)

end IsoComm.V19.Hilb.Curve
