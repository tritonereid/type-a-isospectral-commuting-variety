import Proof.BasedLift
import Proof.EdgeTheorem

/-!
# Affine specialization of decorated determinants for three slots

After normalizing the first row to ones, write the second row as the sum of
two displacements and a common translation. The spectral rows are parametrized
in the same way, with their common translations recorded as variables.
-/

noncomputable section
namespace IsoComm.Three

open MvPolynomial Chart Matrix

variable {n r d e : ℕ}

def switchVar : VarsR n r → VarsR n r
  | .inl p => .inl p
  | .inr v => .inr v.swap

def switchXY : PolyR n r →ₐ[ℂ] PolyR n r := rename switchVar

@[simp] theorem switchXY_X (s : VarsR n r) : switchXY (X s) = X (switchVar s) :=
  rename_X _ _

theorem switchXY_det (rows : Fin n → Fin r) (a b : Fin n → ℕ) :
    switchXY (detTerm rows a b) = detTerm rows b a := by
  rw [detTerm,AlgHom.map_det,detTerm]
  congr 1
  apply Matrix.ext
  intro i j
  simp [AlgHom.mapMatrix_apply,switchVar,mul_right_comm]

theorem switchXY_gen {P : PolyR n r} (h : Generated d P) : Generated d (switchXY P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | const => rw [switchXY,rename_C]; exact .const _
  | add _ _ h k => rw [map_add]; exact h.add k
  | x i _ h => rw [map_mul,switchXY_X]; exact h.y i
  | y i _ h => rw [map_mul,switchXY_X]; exact h.x i
  | det rows a b _ h => rw [map_mul,switchXY_det]; exact h.det _ _ _

abbrev B := PolyR 3 2
abbrev A := EP 3

def center : B →ₐ[ℂ] B :=
  switchXY.comp ((translateY (-X (.inr (.inr 2)))).comp
    (switchXY.comp (translateY (-X (.inr (.inr 2))))))

theorem center_gen {P : B} (h : Generated d P) : Generated d (center P) := by
  simp only [center,AlgHom.comp_apply]
  exact switchXY_gen ((switchXY_gen (h.translateY (Generated.varY 2).neg)).translateY
    (Generated.varY 2).neg)

@[simp] theorem center_g (i : Fin 2) (j : Fin 3) :
    center (X (.inl (i,j))) = X (.inl (i,j)) := by
  simp [center,switchVar,translateYVar]

@[simp] theorem center_x (j : Fin 3) :
    center (X (.inr (.inl j))) = X (.inr (.inl j)) - X (.inr (.inl 2)) := by
  simp [center,switchVar,translateYVar,sub_eq_add_neg]

@[simp] theorem center_y (j : Fin 3) :
    center (X (.inr (.inr j))) = X (.inr (.inr j)) - X (.inr (.inr 2)) := by
  simp [center,switchVar,translateYVar,sub_eq_add_neg]

def diff (i : Fin 3) : Fin 3 → A := ![x i,y i,0]

def monicVar (t : A) : VarsR 3 2 → A
  | .inl (i,j) => if i = 0 then 1 else diff 0 j + t
  | .inr (.inl j) => diff 1 j + z 3 0
  | .inr (.inr j) => diff 2 j + z 3 1

def monic (t : A) : B →ₐ[ℂ] A := aeval (monicVar t)

@[simp] theorem monic_X (t : A) (s : VarsR 3 2) : monic t (X s) = monicVar t s :=
  aeval_X _ _

@[simp] theorem monic_C (t : A) (a : ℂ) : monic t (C a) = C a := (monic t).commutes _

def Witness (d : ℕ) (F : A → A) : Prop := ∃ P : B, Generated d P ∧ ∀ t, monic t P = F t

def Lift (d : ℕ) (P : A) : Prop := Witness d (fun _ => P)

namespace Witness

variable {F G : A → A}

theorem add (h : Witness d F) (k : Witness d G) : Witness d (fun t => F t + G t) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,k⟩ := k
  exact ⟨P+Q,hP.add hQ,fun t => by rw [map_add,h,k]⟩

theorem sub (h : Witness d F) (k : Witness d G) : Witness d (fun t => F t - G t) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,k⟩ := k
  exact ⟨P-Q,hP.sub hQ,fun t => by rw [map_sub,h,k]⟩

theorem mul (h : Witness d F) (k : Witness e G) : Witness (d+e) (fun t => F t * G t) := by
  obtain ⟨P,hP,h⟩ := h
  obtain ⟨Q,hQ,k⟩ := k
  exact ⟨P*Q,hP.mul hQ,fun t => by rw [map_mul,h,k]⟩

theorem congr (h : Witness d F) (he : ∀ t, F t = G t) : Witness d G :=
  (funext he : F = G) ▸ h

end Witness

namespace Lift

variable {P Q : A}

theorem zero (d : ℕ) : Lift d 0 := ⟨0,.zero _,fun _ => map_zero _⟩
theorem one : Lift 0 1 := ⟨1,.one,fun _ => map_one _⟩
theorem const (a : ℂ) : Lift 0 (C a) := ⟨C a,.const _,fun _ => monic_C _ _⟩

theorem add (h : Lift d P) (k : Lift d Q) : Lift d (P+Q) := Witness.add h k
theorem sub (h : Lift d P) (k : Lift d Q) : Lift d (P-Q) := Witness.sub h k
theorem mul (h : Lift d P) (k : Lift e Q) : Lift (d+e) (P*Q) := Witness.mul h k

theorem neg (h : Lift d P) : Lift d (-P) := by simpa using (zero d).sub h

theorem coeff (h : Lift d P) (k : Lift 0 Q) : Lift d (Q*P) := by simpa using k.mul h

theorem diff1 (j : Fin 3) : Lift 0 (diff 1 j) := by
  refine ⟨center (X (.inr (.inl j))),center_gen (Generated.varX j), fun t => ?_⟩
  simp [monicVar,diff]

theorem diff2 (j : Fin 3) : Lift 0 (diff 2 j) := by
  refine ⟨center (X (.inr (.inr j))),center_gen (Generated.varY j), fun t => ?_⟩
  simp [monicVar,diff]

theorem diff_ne {i : Fin 3} (hi : i ≠ 0) (j : Fin 3) : Lift 0 (diff i j) := by
  fin_cases i
  · contradiction
  · exact diff1 j
  · exact diff2 j

theorem x_ne {i : Fin 3} (hi : i ≠ 0) : Lift 0 (x i) := diff_ne hi 0
theorem y_ne {i : Fin 3} (hi : i ≠ 0) : Lift 0 (y i) := diff_ne hi 1

theorem translation (i : Fin 2) : Lift 0 (z 3 i) := by
  fin_cases i
  · exact ⟨X (.inr (.inl 2)),.varX _,fun _ => by simp [monicVar,diff]⟩
  · exact ⟨X (.inr (.inr 2)),.varY _,fun _ => by simp [monicVar,diff]⟩

end Lift

def localPow (a b : ℕ) : Fin 3 → A := fun j => diff 1 j ^ a * diff 2 j ^ b

def Spectral (U V : A) : Prop := ∃ a b, localPow a b = ![U,V,0]

theorem Spectral.coord {i : Fin 3} (hi : i ≠ 0) : Spectral (x i) (y i) := by
  fin_cases i
  · contradiction
  · exact ⟨1,0,by funext j; simp [localPow,diff]⟩
  · exact ⟨0,1,by funext j; simp [localPow,diff]⟩

theorem Spectral.mul {U V F G : A} (h : Spectral U V) (k : Spectral F G) :
    Spectral (U*F) (V*G) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a+c,b+d,?_⟩
  have he : localPow (a+c) (b+d) = fun j => localPow a b j * localPow c d j := by
    funext j
    simp only [localPow,pow_add]
    ring
  rw [he,h,k]
  funext j; fin_cases j <;> simp

def line (r : Fin 2) (a b : ℕ) (t : A) (j : Fin 3) : A :=
  (if r = 0 then 1 else diff 0 j + t) * localPow a b j

theorem witness_det (rows : Fin 3 → Fin 2) (a b : Fin 3 → ℕ) :
    Witness 1 (fun t => (Matrix.of fun i j => line (rows i) (a i) (b i) t j).det) := by
  refine ⟨center (detTerm rows a b),center_gen (.term _ _ _),fun t => ?_⟩
  rw [detTerm,AlgHom.map_det,AlgHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  simp [AlgHom.mapMatrix_apply,line,localPow,monicVar,diff,mul_assoc]

end IsoComm.Three
