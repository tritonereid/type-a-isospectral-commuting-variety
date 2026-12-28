import Proof.V23StalkTerm

/-! # Invariant lifts in every nonzero stable subquotient of the stalk -/

noncomputable section
namespace IsoComm.V23.Sheaves
open V19 V19.Hyper V19.Cx V19.Hilb V19.Hilb.External V19.Hilb.Compare
open AlgebraicGeometry CategoryTheory DerivedCategory
open scoped Classical IsoComm.V23.Affine
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ} (p : PrimeSpectrum (R n m)) (d : ℕ)

abbrev pair := StablePair (sGerm p d)

def stable (W : pair p d) : Prop :=
  (∀ (j : Fin m) (h : Plane) x, x ∈ W.upper → qGerm p d (Evaluation.slot j h) x ∈ W.upper) ∧
  (∀ (j : Fin m) (h : Plane) x, x ∈ W.lower → qGerm p d (Evaluation.slot j h) x ∈ W.lower)

lemma stable_comap (M : Submodule (localRing p) (atTerm p d))
    (hs : ∀ τ x, x ∈ M → sGerm p d τ x ∈ M)
    (hq : ∀ (j : Fin m) (h : Plane) x, x ∈ M → qGerm p d (Evaluation.slot j h) x ∈ M) :
    Cx.Stable p.asIdeal (stalkS p.asIdeal d) (stalkQ p.asIdeal d)
      (M.comap (readTerm p d).toLinearMap) := by
  apply (stable_iff _ _ _).mp
  constructor
  · intro τ x hx
    change readTerm p d (stalkS p.asIdeal d τ x) ∈ M
    rw [← readTerm_s]
    exact hs τ _ hx
  · intro j h x hx
    change readTerm p d (stalkQ p.asIdeal d (Evaluation.slot j h) x) ∈ M
    rw [← readTerm_q]
    exact hq j h _ hx

theorem detect (ha : (PrimeStratum p.asIdeal).rank = d+1)
    (W : pair p (d+1)) (hW : stable p (d+1) W) [Nontrivial W.quotient] : W.fixedClass := by
  have hupper := stable_comap p _ W.upper W.upper_action hW.1
  have hlower := stable_comap p _ W.lower W.lower_action hW.2
  have hlt : W.lower.comap (readTerm p (d+1)).toLinearMap <
      W.upper.comap (readTerm p (d+1)).toLinearMap := by
    refine lt_of_le_not_ge (Submodule.comap_mono W.le) fun h => W.strict.not_ge ?_
    intro x hx
    obtain ⟨x,rfl⟩ := (readTerm p (d+1)).surjective x
    exact h (show x ∈ W.upper.comap (readTerm p (d+1)).toLinearMap from hx)
  obtain ⟨x,hx,hx',hfix⟩ := (Cx.lemma44 p.asIdeal d ha).2.2 _ _ hlt hupper hlower
  apply W.fixed
  refine ⟨readTerm p (d+1) x,hx,hx',fun τ => ?_⟩
  rw [readTerm_s,hfix]

theorem lemma410 (ha : (PrimeStratum p.asIdeal).rank = d+1) :
    (∀ a, (PrimeStratum p.asIdeal).rank < a → Subsingleton ↥(atTerm p a)) ∧
    Function.Exact (dGerm p d) (dGerm p (d+1)) ∧
    ∀ W : pair p (d+1), stable p (d+1) W → Nontrivial W.quotient → W.fixedClass :=
  ⟨fun a ha' => (readTerm p a).toEquiv.subsingleton_congr.mp
    ((Cx.lemma44 p.asIdeal d ha).1 a ha'),d_exact p d ha,fun W hw _ => detect p d ha W hw⟩

end IsoComm.V23.Sheaves
