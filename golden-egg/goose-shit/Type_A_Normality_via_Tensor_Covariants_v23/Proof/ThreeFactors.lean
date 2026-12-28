import Proof.ThreeLift

/-!
# Balancing a Vandermonde factor against a spectral determinant
-/

noncomputable section
namespace IsoComm.Three
open Matrix Chart

def X₀ : A := x 0
def Y₀ : A := y 0
def E : A := X₀ * Y₀ * (X₀ - Y₀)

def w (U V : A) := X₀ * V - Y₀ * U
def wt (U V t : A) := X₀ * (Y₀ + t) * V - Y₀ * (X₀ + t) * U

variable {U V F G : A}

theorem localPow_zero : localPow 0 0 = fun _ => 1 := by
  funext j; simp [localPow]

theorem Spectral.pure (h : Spectral U V) (k : Spectral F G) :
    Lift 1 (U * G - V * F) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine (witness_det ![0,0,0] ![0,a,c] ![0,b,d]).congr ?_
  intro t
  simp [Matrix.det_fin_three,line,localPow_zero,h,k]

theorem Spectral.active (h : Spectral U V) : Lift 1 (w U V) := by
  obtain ⟨a,b,h⟩ := h
  refine (witness_det ![0,1,0] ![0,0,a] ![0,0,b]).congr ?_
  intro t
  simp [Matrix.det_fin_three,line,localPow_zero,h,diff,w,X₀,Y₀]
  ring

theorem Spectral.twisted (h : Spectral U V) : Witness 1 (wt U V) := by
  obtain ⟨a,b,h⟩ := h
  refine (witness_det ![0,1,1] ![0,0,a] ![0,0,b]).congr ?_
  intro t
  simp [Matrix.det_fin_three,line,localPow_zero,h,diff,wt,X₀,Y₀]
  ring

theorem Spectral.balanced (h : Spectral U V) (k : Spectral F G) :
    Lift 2 (E * (U * G - V * F)) := by
  have hw : Witness 1 (fun _ => w U V) := h.active
  have kw : Witness 1 (fun _ => w F G) := k.active
  refine ((hw.mul k.twisted).sub (h.twisted.mul kw)).congr ?_
  intro t
  simp only [w,wt,E]
  ring

variable {i j k : Fin 3}

theorem lift_wedge (i j : Fin 3) : Lift 1 (wedge i j) := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; rw [wedge,mul_comm,sub_self]; exact .zero 1
    · exact (Spectral.coord hj).active
  · by_cases hj : j = 0
    · subst j
      have h : wedge i 0 = -w (x i) (y i) := by unfold wedge w X₀ Y₀; ring
      rw [h]
      exact (Spectral.coord hi).active.neg
    · exact (Spectral.coord hi).pure (Spectral.coord hj)

theorem lift_cube (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) :
    Lift 1 (cube i j k) := by
  have he : cube i j k = x k * wedge i j -
      (x i * (y j * y k) - y i * (x j * x k)) := by unfold cube wedge; ring
  rw [he]
  exact ((lift_wedge i j).coeff (Lift.x_ne hk)).sub
    ((Spectral.coord hi).pure ((Spectral.coord hj).mul (Spectral.coord hk)))

theorem lift_cube_left (hj : j ≠ 0) (hk : k ≠ 0) : Lift 1 (cube 0 j k) := by
  have he : cube 0 j k = x k * wedge 0 j - w (x j * x k) (y j * y k) := by
    unfold cube wedge w X₀ Y₀; ring
  rw [he]
  exact ((lift_wedge 0 j).coeff (Lift.x_ne hk)).sub
    ((Spectral.coord hj).mul (Spectral.coord hk)).active

theorem lift_cube_right (hi : i ≠ 0) (hk : k ≠ 0) : Lift 1 (cube i 0 k) := by
  have he : cube i 0 k = y k * wedge 0 i - w (x i * x k) (y i * y k) := by
    unfold cube wedge w X₀ Y₀; ring
  rw [he]
  exact ((lift_wedge 0 i).coeff (Lift.y_ne hk)).sub
    ((Spectral.coord hi).mul (Spectral.coord hk)).active

theorem lift_cube_diff (hi : i ≠ 0) (hj : j ≠ 0) : Lift 1 (cube i j 0) := by
  have he : cube i j 0 = x i * wedge 0 j + y j * wedge 0 i -
      w (x i * x j) (y i * y j) := by
    unfold cube wedge w X₀ Y₀; ring
  rw [he]
  exact (((lift_wedge 0 j).coeff (Lift.x_ne hi)).add
    ((lift_wedge 0 i).coeff (Lift.y_ne hj))).sub
    ((Spectral.coord hi).mul (Spectral.coord hj)).active

inductive Pure : A → Prop
  | wedge (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) : Pure (wedge i j)
  | cube (i j k : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) : Pure (cube i j k)

theorem Pure.lift {P : A} (h : Pure P) : Lift 1 P := by
  cases h with
  | wedge => exact lift_wedge _ _
  | cube _ _ _ hi hj hk => exact lift_cube hi hj hk

theorem Pure.balanced {P : A} (h : Pure P) : Lift 2 (E * P) := by
  cases h with
  | wedge i j hi hj => exact (Spectral.coord hi).balanced (Spectral.coord hj)
  | cube i j k hi hj hk =>
    have he : E * Three.cube i j k = x k * (E * Three.wedge i j) -
        E * (x i * (y j * y k) - y i * (x j * x k)) := by
      unfold Three.cube Three.wedge; ring
    rw [he]
    exact (((Spectral.coord hi).balanced (Spectral.coord hj)).coeff (Lift.x_ne hk)).sub
      ((Spectral.coord hi).balanced ((Spectral.coord hj).mul (Spectral.coord hk)))

end IsoComm.Three
