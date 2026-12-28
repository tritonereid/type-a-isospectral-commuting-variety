import Proof.V19CxGeneric
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.FiniteStability

/-!
# Simultaneous parameters on all primes lying over a fixed prime
-/

noncomputable section
namespace IsoComm.V19.Compress

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (P : Ideal R) [P.IsPrime]

def toFiber (A : Type) [CommRing A] [Algebra R A] : A →+* P.Fiber A :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma over_fiber (q : Ideal A) (hq : q.IsPrime) (he : P = Ideal.under R q) :
    ∃ Q : Ideal (P.Fiber A), Q.IsPrime ∧ Ideal.comap (toFiber P A) Q = q := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber R A P
  let y : P.primesOver A := ⟨q,hq,⟨he⟩⟩
  refine ⟨(e y).asIdeal,(e y).isPrime,?_⟩
  exact congrArg Subtype.val (e.symm_apply_apply y)

variable {t : ℕ} {B : Fin t → Type} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, Algebra.FiniteType R (B i)]

theorem parameters_over (f : ∀ i, ℂ →+* B i) (x : ∀ i, Fin t → B i)
    (hx : ∀ i, x i i = 1) (d : ℕ) (hd : ∀ i, ringKrullDim (P.Fiber (B i)) ≤ d) :
    ∃ c : Fin (d+1) → Fin t → ℂ, ∀ i, ∀ q : Ideal (B i), q.IsPrime →
      P = Ideal.under R q → ¬ ∀ k, combination f x i (c k) ∈ q := by
  have hn : ∀ i, IsNoetherianRing (P.Fiber (B i)) := fun i =>
    Algebra.FiniteType.isNoetherianRing P.ResidueField _
  let a := fun i => (toFiber P (B i)).comp (f i)
  let y := fun i j => toFiber P (B i) (x i j)
  obtain ⟨c,hc⟩ := parameters a y (fun i => by simp [y,hx]) d hd
  refine ⟨c,fun i q hq he h => ?_⟩
  obtain ⟨Q,hQ,hQ'⟩ := over_fiber P q hq he
  have hle : equations a y c i ≤ Q := by
    refine (equations_le a y).mpr fun k => ?_
    have hmap := h k
    rw [← hQ',Ideal.mem_comap] at hmap
    simpa only [combination,map_sum,map_mul,a,y,RingHom.comp_apply] using hmap
  exact hQ.ne_top (top_unique ((hc i) ▸ hle))

end IsoComm.V19.Compress
