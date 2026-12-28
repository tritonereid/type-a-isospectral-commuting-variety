import Proof.Action
import Proof.Trace
import Mathlib.RingTheory.Adjoin.FG

namespace IsoComm

lemma generators_finite (n : ℕ) : (generators n).Finite := by
  let u : Fin n × Fin n → Param n → ℂ := fun ij p => x p ij.1 ij.2
  let v : Fin n × Fin n → Param n → ℂ := fun ij p => y p ij.1 ij.2
  let a : Fin n → Param n → ℂ := fun i p => p.2.1 i
  let b : Fin n → Param n → ℂ := fun i p => p.2.2 i
  apply ((Set.finite_range u).union ((Set.finite_range v).union
    ((Set.finite_range a).union (Set.finite_range b)))).subset
  intro f hf
  rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact .inl ⟨(i,j), rfl⟩
  · exact .inr (.inl ⟨(i,j),rfl⟩)
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  · exact .inr (.inr (.inr ⟨i,rfl⟩))

lemma coordFG (n : ℕ) : (Coord n).FG :=
  Subalgebra.fg_def.mpr ⟨generators n, generators_finite n, rfl⟩

instance coordNoetherian (n : ℕ) : IsNoetherianRing (Coord n) :=
  isNoetherianRing_of_fg (coordFG n)

instance coordSLNoetherian (n : ℕ) : IsNoetherianRing (CoordSL n) :=
  isNoetherianRing_of_fg ((coordFG n).map (centerPull n))

end IsoComm
