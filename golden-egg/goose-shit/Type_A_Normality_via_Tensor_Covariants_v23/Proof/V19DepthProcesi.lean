import Proof.V19DepthOrbit

/-!
# Finite projectivity of the ordered algebra

All charts use the same finite family of polynomials. On a nonempty
intersection, choose any of its defining Plücker coordinates and take
the corresponding normalized alternating traces as the dual coordinates.
This is a finite splitting over the invariant chart, obtained directly
from polynomial interpolation.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open scoped Classical
set_option synthInstance.maxHeartbeats 100000

abbrev sepAt (n m : ℕ) (j : Fin (count n m)) := sep n (index n m j).val

abbrev Gen (n m : ℕ) := Σ j : Fin (count n m), (sepAt n m j).ι

def generator (n m : ℕ) (t : Gen n m) : R n m := (sepAt n m t.1).left t.2

variable {n m : ℕ} {S : Finset (Fin (count n m))}

def dual (hS : S.Nonempty) (t : Gen n m) : U S →ₗ[base n m S] base n m S :=
  if h : t.1 = hS.choose then
    normalizedTrace (⟨t.1,by rw [h]; exact hS.choose_spec⟩ : ↥S) ((sepAt n m t.1).right t.2)
  else 0

theorem expand (hS : S.Nonempty) (x : U S) :
    ∑ t, dual hS t x • onChart S (generator n m t) = x := by
  rw [Fintype.sum_sigma,Fintype.sum_eq_single hS.choose]
  · simp only [dual]
    exact local_expand (⟨hS.choose,hS.choose_spec⟩ : ↥S) x
  · intro j hj
    simp [dual,hj]

def coords (hS : S.Nonempty) : U S →ₗ[base n m S] (Gen n m → base n m S) :=
  LinearMap.pi (dual hS)

def assemble (S : Finset (Fin (count n m))) :
    (Gen n m → base n m S) →ₗ[base n m S] U S where
  toFun f := ∑ t, f t • onChart S (generator n m t)
  map_add' f g := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r f := by simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul,RingHom.id_apply]

theorem assemble_coords (hS : S.Nonempty) :
    (assemble S).comp (coords hS) = LinearMap.id :=
  LinearMap.ext (expand hS)

theorem assemble_surjective (hS : S.Nonempty) : Function.Surjective (assemble S) :=
  fun x => ⟨coords hS x,expand hS x⟩

theorem finite (hS : S.Nonempty) : Module.Finite (base n m S) (U S) :=
  Module.Finite.of_surjective (assemble S) (assemble_surjective hS)

theorem projective (hS : S.Nonempty) : Module.Projective (base n m S) (U S) :=
  Module.Projective.of_split (coords hS) (assemble S) (assemble_coords hS)

theorem flat (hS : S.Nonempty) : Module.Flat (base n m S) (U S) := by
  have := projective hS
  infer_instance

end IsoComm.V19.Hilb.Procesi
