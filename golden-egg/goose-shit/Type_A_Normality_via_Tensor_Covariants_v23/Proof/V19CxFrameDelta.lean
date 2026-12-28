import Proof.V19CxFrameIdeal

/-!
# Every ordered list of distinct bounded monomials indexes a determinant chart
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


def sample (n m : ℕ) : R n m →+* ℂ :=
  MvPolynomial.eval (Sum.elim (fun _ => 0) (Sum.elim
    (fun k : Fin m => (2:ℂ) ^ (m*k.val)) (fun k : Fin m => (2:ℂ) ^ k.val)))

lemma sample_x (n : ℕ) (k : Fin m) :
    sample n m (px n k) = (2:ℂ) ^ (m*k.val) := by simp [sample,px]

lemma sample_y (n : ℕ) (k : Fin m) :
    sample n m (py n k) = (2:ℂ) ^ k.val := by simp [sample,py]

def encode (b : Box m) (j : Fin m) : ℂ := 2 ^ (finProdFinEquiv (b j)).val

lemma encode_injective {b : Box m} (h : Function.Injective b) : Function.Injective (encode b) := by
  intro i j he
  apply h
  apply finProdFinEquiv.injective
  apply Fin.ext
  apply Nat.pow_right_injective (a:=2) le_rfl
  unfold encode at he
  exact_mod_cast he

lemma sample_delta (n : ℕ) (b : Box m) :
    (sample n m).mapMatrix (evalMatrix n b) = (vandermonde (encode b))ᵀ := by
  ext k j : 1
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,evalMatrix,of_apply,map_mul,map_pow,
    sample_x,sample_y,transpose_apply,vandermonde_apply,encode,finProdFinEquiv_apply_val,← pow_mul,
    ← pow_add]
  congr 1
  ring

theorem delta_ne (n : ℕ) {b : Box m} (h : Function.Injective b) : delta n b ≠ 0 := by
  intro he
  have hz := congrArg (sample n m) he
  rw [delta,RingHom.map_det,sample_delta,det_transpose,map_zero] at hz
  exact det_vandermonde_ne_zero_iff.mpr (encode_injective h) hz

end IsoComm.V19.Hilb.Frame

