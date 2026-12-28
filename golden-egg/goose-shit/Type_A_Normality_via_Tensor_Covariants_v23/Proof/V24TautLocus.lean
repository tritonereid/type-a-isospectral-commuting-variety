import Proof.V24TautPush
import Mathlib.RingTheory.Nullstellensatz

/-!
# The reduced union of marked diagonals and the restriction arrow

The active spectator coordinates are required to equal one of the
ordered points. In particular a single mark gives precisely the union
of diagonals used in Lemma 4.7. The arrow is surjective before tilde
and is an epimorphism of sheaves on the ambient affine scheme.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


open MvPolynomial

def locus (n : ℕ) (D : Finset (Fin m)) : Set (CoordIndex n m → ℂ) :=
  {x | ∀ k ∈ D, ∃ j : Fin n,
    x (.inr (.inl k)) = x (.inl (.inl j)) ∧ x (.inr (.inr k)) = x (.inl (.inr j))}

lemma repl_mem {c : Labels n m} (hc : Valid D c) (x : CoordIndex n m → ℂ) :
    x ∘ repl c ∈ locus n D := by
  intro k hk
  obtain ⟨j,hj⟩ := hc.active k hk
  exact ⟨j, by simp [repl,hj,varX,varY]⟩

lemma fixed {x : CoordIndex n m → ℂ} (hx : x ∈ locus n D) :
    ∃ c : Labels n m, Valid D c ∧ x ∘ repl c = x := by
  choose j hj using (show ∀ k : ↥D, ∃ j : Fin n,
    x (.inr (.inl k.val)) = x (.inl (.inl j)) ∧ x (.inr (.inr k.val)) = x (.inl (.inr j))
    from fun k => hx k.val k.property)
  let c : Labels n m := fun k => if h : k ∈ D then .inl (j ⟨k,h⟩) else .inr k
  refine ⟨c,⟨fun k hk => ⟨j ⟨k,hk⟩,by simp [c,hk]⟩,fun k hk => by simp [c,hk]⟩,?_⟩
  funext i
  rcases i with i|(k|k)
  · rfl
  · by_cases h : k ∈ D
    · simpa [repl,c,h,varX] using (hj ⟨k,h⟩).1.symm
    · simp [repl,c,h,varX]
  · by_cases h : k ∈ D
    · simpa [repl,c,h,varY] using (hj ⟨k,h⟩).2.symm
    · simp [repl,c,h,varY]

theorem locus_ideal (n : ℕ) (D : Finset (Fin m)) :
    graphIdeal n D = vanishingIdeal ℂ (locus n D) := by
  ext p
  rw [mem_graphIdeal,mem_vanishingIdeal_iff]
  constructor
  · intro hp x hx
    obtain ⟨c,hc,e⟩ := fixed hx
    rw [aeval_eq_eval,← e,← eval_rename]
    change eval x (ev c p) = 0
    rw [hp _ hc,map_zero]
  · intro hp c hc
    apply MvPolynomial.funext
    intro x
    rw [ev,eval_rename,map_zero,← aeval_eq_eval]
    exact hp _ (repl_mem hc x)

theorem single_mark (n : ℕ) (i : Fin m) :
    graphIdeal n {i} = vanishingIdeal ℂ
      (⋃ j : Fin n, {x : CoordIndex n m → ℂ |
        x (.inr (.inl i)) = x (.inl (.inl j)) ∧ x (.inr (.inr i)) = x (.inl (.inr j))}) := by
  rw [locus_ideal]
  congr 1
  ext x
  simp [locus]

theorem epi_restriction (n : ℕ) (h : D ⊆ E) : Epi (restriction n h) :=
  (ModuleCat.epi_iff_surjective _).mpr (polyMap_surjective n h)

private lemma tilde_epi {A : CommRingCat.{0}} {M N : ModuleCat.{0} A} (f : M ⟶ N)
    [Epi f] : Epi ((tilde.functor A).map f) := Functor.map_epi _ _

theorem epi_polygraph (n : ℕ) (h : D ⊆ E) : Epi (polygraphMap n h) := by
  have := epi_restriction n h
  exact tilde_epi (A := targetRing n m) (restriction n h)

end IsoComm.V23.Taut
