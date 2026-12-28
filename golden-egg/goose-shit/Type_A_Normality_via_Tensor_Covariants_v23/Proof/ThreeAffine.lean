import Proof.ThreeCharge
import Proof.ThreeWeight

/-!
# The affine chart for three colours

Two matrix displacements and two spectral displacements make up each vector.
The determinant of the three normalized rows is the two-by-two minor of
the matrix displacements.
-/

noncomputable section
namespace IsoComm.Three

open MvPolynomial Matrix Chart

abbrev D := EP 4
abbrev H := PolyR 3 3

def liftMatrix (i : Fin 3) (j : Fin 4) : ℂ := if i.castSucc = j then 1 else 0
def embed3 : A →ₐ[ℂ] D := transform liftMatrix
def cut4 : D →ₐ[ℂ] A := transform (fun i j => liftMatrix j i)

@[simp] theorem embed3_x (i : Fin 3) : embed3 (x i) = x i.castSucc := by
  simp [embed3,liftMatrix,ite_mul]
@[simp] theorem embed3_y (i : Fin 3) : embed3 (y i) = y i.castSucc := by
  simp [embed3,liftMatrix,ite_mul]
@[simp] theorem embed3_z (i : Fin 2) : embed3 (z 3 i) = z 4 i := transform_z _ _
@[simp] theorem embed3_C (a : ℂ) : embed3 (C a) = C a := embed3.commutes _

@[simp] theorem cut4_x (i : Fin 3) : cut4 (x i.castSucc) = x i := by
  simp [cut4,liftMatrix,ite_mul]
@[simp] theorem cut4_y (i : Fin 3) : cut4 (y i.castSucc) = y i := by
  simp [cut4,liftMatrix,ite_mul]
@[simp] theorem cut4_z (i : Fin 2) : cut4 (z 4 i) = z 3 i := transform_z _ _

def selectRow (i : Fin 4) : Fin 3 → D := ![x i,y i,0]

def normalVar (t s : D) : VarsR 3 3 → D
  | .inl (i,j) => if i = 0 then 1 else if i = 1 then selectRow 0 j + t else selectRow 3 j + s
  | .inr (.inl j) => selectRow 1 j + z 4 0
  | .inr (.inr j) => selectRow 2 j + z 4 1

def normal (t s : D) : H →ₐ[ℂ] D := aeval (normalVar t s)

@[simp] theorem normal_X (t s : D) (i : VarsR 3 3) :
    normal t s (X i) = normalVar t s i := aeval_X _ _

@[simp] theorem normal_C (t s : D) (a : ℂ) : normal t s (C a) = C a :=
  (normal t s).commutes _

def AffineLift (d : ℕ) (P : D) : Prop :=
  ∃ Q : H, Generated d Q ∧ ∀ t s : ℂ, normal (C t) (C s) Q = P

def addRow : B →ₐ[ℂ] H :=
  rename (Sum.map (Prod.map Fin.castSucc id) id)

theorem addRow_det (rows : Fin 3 → Fin 2) (a b : Fin 3 → ℕ) :
    addRow (detTerm rows a b) = detTerm (Fin.castSucc ∘ rows) a b := by
  rw [detTerm,AlgHom.map_det,detTerm]
  congr 1
  apply Matrix.ext
  intro i j
  simp [AlgHom.mapMatrix_apply,addRow]

theorem addRow_gen {d : ℕ} {P : B} (h : Generated d P) : Generated d (addRow P) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | const c => rw [addRow,rename_C]; exact .const _
  | add _ _ h k => rw [map_add]; exact h.add k
  | x i _ h => rw [map_mul,addRow,rename_X]; exact h.x i
  | y i _ h => rw [map_mul,addRow,rename_X]; exact h.y i
  | det rows a b _ h => rw [map_mul,addRow_det]; exact h.det _ _ _

theorem embed3_diff (i : Fin 3) (j : Fin 3) : embed3 (diff i j) = selectRow i.castSucc j := by
  fin_cases j <;> simp [diff,selectRow]

theorem normal_addRow (t s : ℂ) (P : B) :
    normal (C t) (C s) (addRow P) = embed3 (monic (C t) P) := by
  have he : (normal (C t) (C s)).comp addRow = embed3.comp (monic (C t)) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩ | (j | j))
    · fin_cases i <;> simp [addRow,monicVar,normalVar,embed3_diff]
    · simp [addRow,monicVar,normalVar,embed3_diff]
    · simp [addRow,monicVar,normalVar,embed3_diff]
  exact DFunLike.congr_fun he P

variable {d e m p : ℕ}

theorem Lift.affine {P : A} (h : Lift d P) : AffineLift d (embed3 P) := by
  obtain ⟨Q,hQ,h⟩ := h
  exact ⟨addRow Q,addRow_gen hQ,fun t s => by rw [normal_addRow,h]⟩

theorem AffineLift.mul {P Q : D} (h : AffineLift d P) (k : AffineLift e Q) :
    AffineLift (d+e) (P*Q) := by
  obtain ⟨U,hU,h⟩ := h
  obtain ⟨V,hV,k⟩ := k
  exact ⟨U*V,hU.mul hV,fun t s => by rw [map_mul,h,k]⟩

theorem AffineLift.zero (d : ℕ) : AffineLift d 0 := ⟨0,.zero _,fun _ _ => map_zero _⟩

def Δ : D := wedge 0 3

theorem det_affine : AffineLift 1 Δ := by
  refine ⟨detTerm id 0 0,.term _ _ _,fun t s => ?_⟩
  rw [detTerm,AlgHom.map_det,Matrix.det_fin_three]
  simp [AlgHom.mapMatrix_apply,normalVar,selectRow,Δ,wedge]
  ring

theorem Δ_ne : Δ ≠ 0 := by
  intro h
  have e := congrArg (eval (point ![1,0,0,0] ![0,0,0,1] 0)) h
  simp [Δ,wedge,x,y,point] at e

def V : D := cube 0 0 0

theorem embed3_E : embed3 E = V := by
  simp [E,X₀,Y₀,V,cube]

theorem Reserve.balance_upto {P : A} (h : Reserve p m P) (he : e ≤ p) :
    Lift (m+p+e) (E^e * P) := by
  induction h generalizing e with
  | zero => rw [mul_zero]; exact .zero _
  | base h =>
    have : e = 0 := by omega
    subst e
    simpa using h
  | add _ _ h k => rw [mul_add]; exact (h he).add (k he)
  | @extra p a P Q _ k h =>
    cases e with
    | zero =>
      rw [← mul_assoc]
      exact (h (e := 0) (Nat.zero_le _)).mul k.lift
    | succ e =>
      rw [show a+(p+1)+(e+1) = a+p+e+2 by omega,pow_succ,mul_mul_mul_comm]
      exact (h (e := e) (by omega)).mul k.balanced

theorem Good.lift_upto {P : A} (h : Good d P) (hw : IsWeightedHomogeneous uWeight P m)
    (he : m + e ≤ d) : Lift (d+e) (E^e * P) := by
  have hR := h.edge.charge hw 0 0 1 (.base .one) (by omega)
  simp only [zero_add,mul_one] at hR
  simpa [Nat.add_sub_of_le (show m ≤ d by omega)] using hR.balance_upto (e := e) (by omega)

end IsoComm.Three
