import Proof.V19DepthDimSaturation
import Proof.V19DepthDimChart
import Proof.V19CovSmooth
import Proof.V19CxRegY

/-!
# The curvilinear open detects classes supported on a diagonal

A section modulo the independent y-differences, killed by the
corresponding x-differences, is zero if its restriction to the x-open
is zero. The result holds on every nonempty ordered chart intersection.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

theorem probe_at (S : Finset (Fin (count n m))) (a : ↥S)
    (rep : Fin m → Fin m) (D : Finset (Fin m)) (hr : ∀ i ∈ D, rep i ∉ D)
    (x : U S) (hx : ∀ i ∈ D, inc S (dx n rep i) * x ∈ I S rep D)
    (hpow : ∃ k : ℕ, (ratioAt a)^k * x ∈ I S rep D) : x ∈ I S rep D := by
  have hS : S.Nonempty := ⟨a.val,a.property⟩
  let l := D.toList.map fun i => inc S (dy n rep i)
  have he : I S rep D = Ideal.ofList l := by
    unfold I Ideal.ofList
    congr 1
    ext t
    simp [l,Set.mem_image]
  have : Algebra.FiniteType (R n m) (U S) := Fiber.chart_finite S
  have : IsNoetherianRing (U S) := Algebra.FiniteType.isNoetherianRing (R n m) _
  rw [he]
  apply Dimension.regular_colon l (regular_I S hS rep D hr) x
  intro P _ hp
  rw [← he] at hp

  have h1 : ∀ i ∈ D, inc S (dx n rep i) ∈ P :=
    fun i hi => hp (Submodule.mem_colon_singleton.mpr (hx i hi))
  have h2 : ∀ i ∈ D, inc S (dy n rep i) ∈ P :=
    fun i hi => hp (Submodule.mem_colon_singleton.mpr
      ((I S rep D).mul_mem_right x (Ideal.subset_span ⟨i,hi,rfl⟩)))
  obtain ⟨k,hk⟩ := hpow
  have h3 : ratioAt a ∈ P := Ideal.IsPrime.mem_of_pow_mem inferInstance k
    (hp (Submodule.mem_colon_singleton.mpr hk))
  have hd := Dimension.chart a rep D hr P h1 h2 h3
  rw [show l.length = D.card by simp [l]]
  exact strict_depth S hS P D.card hd

theorem probe (a : Fin (count n m)) (rep : Fin m → Fin m)
    (D : Finset (Fin m)) (hr : ∀ i ∈ D, rep i ∉ D)
    (x : U {a}) (hx : ∀ i ∈ D, inc {a} (dx n rep i) * x ∈ I {a} rep D)
    (hpow : ∃ k : ℕ, (ratioX a)^k * x ∈ I {a} rep D) : x ∈ I {a} rep D :=
  probe_at {a} ⟨a,Finset.mem_singleton_self _⟩ rep D hr x hx hpow

end IsoComm.V19.Hilb.Curve
