import Proof.EdgeArc
import Proof.MinorKernel

/-!
# Three-diagonal interpolation without a degree bound

The intersection of the d-th powers of the three diagonal ideals is generated
by products of d minors and edge cubics. Restricting to one or two coordinates
is justified by the adjoint property of the Fischer form.
-/

noncomputable section
namespace IsoComm.Three

open MvPolynomial Fischer

variable {r s d : ℕ}

theorem triple_dvd {σ : Type*} {i j : σ} (hij : i ≠ j) {P : Pol σ}
    (hx : X i ^ d ∣ P) (hy : X j ^ d ∣ P) (hd : (X i - X j) ^ d ∣ P) :
    (X i * X j * (X i - X j)) ^ d ∣ P := by
  have hi : Prime (X i : Pol σ) := prime_X
  have hj : Prime (X j : Pol σ) := prime_X
  have hid : ¬ (X i : Pol σ) ∣ X i - X j := by
    intro h
    exact hij (by simpa using dvd_sub (dvd_refl (X i)) h)
  have hjd : ¬ (X j : Pol σ) ∣ X i - X j := by
    intro h
    exact hij.symm (by simpa using dvd_add h (dvd_refl (X j)))
  obtain ⟨Q,rfl⟩ := hd
  obtain ⟨R,rfl⟩ := hi.pow_dvd_of_dvd_mul_left d (fun h => hid (hi.dvd_of_dvd_pow h)) hx
  have hR := hj.pow_dvd_of_dvd_mul_left d (fun h => hjd (hj.dvd_of_dvd_pow h)) hy
  obtain ⟨S,rfl⟩ := hj.pow_dvd_of_dvd_mul_left d
    (fun h => hij.symm (X_dvd_X.mp (hj.dvd_of_dvd_pow h))) hR
  exact ⟨S,by simp only [mul_pow]; ring⟩

def axis (l : Fin 3) : EP 1 :=
  if l = 0 then x 0 else if l = 1 then y 0 else x 0 - y 0

def recoverMap (l : Fin 3) : EP 1 →ₐ[ℂ] EP 1 :=
  aeval (Sum.elim (fun i => if l = 0 then 1 else x i)
    (Sum.elim (fun _ => if l = 0 then y 0 else if l = 1 then 1 else -1) (z 1)))

theorem recover {P : EP 1} (h : Good d P) (l : Fin 3) : axis l ^ d ∣ P := by
  let φ := Polynomial.eval₂AlgHom (recoverMap l) (axis l) (fun _ => Commute.all _ _)
  have hX : φ Polynomial.X = axis l := Polynomial.eval₂_X (recoverMap l).toRingHom _
  have hC (Q : EP 1) : φ (Polynomial.C Q) = recoverMap l Q :=
    Polynomial.eval₂_C (recoverMap l).toRingHom _
  have he : φ.comp (edgeArc l) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro (i | (i | i))
    · change φ (edgeArc l (x i)) = x i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [edgeArc_x,hi]
      fin_cases l <;> simp [arcX,map_mul,hX,hC,recoverMap,x,axis]
    · change φ (edgeArc l (y i)) = y i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [edgeArc_y,hi]
      fin_cases l <;> simp [arcY,map_mul,hX,hC,recoverMap,x,y,axis]
    · change φ (edgeArc l (z 1 i)) = z 1 i
      rw [edgeArc_z,hC,recoverMap,z,aeval_X]
      rfl
  have hd := map_dvd φ (h l)
  rw [map_pow,hX,← AlgHom.comp_apply,he] at hd
  exact hd

theorem good_one {P : EP 1} (h : Good d P) : Edge d P := by
  have h0 : x (r := 1) 0 ^ d ∣ P := by simpa [axis] using recover h 0
  have h1 : y (r := 1) 0 ^ d ∣ P := by simpa [axis] using recover h 1
  have h2 : (x (r := 1) 0 - y 0) ^ d ∣ P := by simpa [axis] using recover h 2
  have hd : cube (r := 1) 0 0 0 ^ d ∣ P := triple_dvd (by simp) h0 h1 h2
  obtain ⟨R,rfl⟩ := hd
  rw [mul_comm]
  apply Edge.coeff
  clear h0 h1 h2 h
  induction d with
  | zero => exact .base _
  | succ d ih => rw [pow_succ]; exact ih.cube _ _ _

def point (a b : Fin r → ℂ) (c : Fin 2 → ℂ) : EV r → ℂ := Sum.elim a (Sum.elim b c)

theorem eval_transform (L : Fin r → Fin s → ℂ) (a b : Fin s → ℂ) (c : Fin 2 → ℂ)
    (P : EP r) :
    eval (point a b c) (transform L P) =
      eval (point (fun i => ∑ j, L i j * a j) (fun i => ∑ j, L i j * b j) c) P := by
  have he : (aeval (R := ℂ) (point a b c)).comp (transform L) =
      aeval (point (fun i => ∑ j, L i j * a j) (fun i => ∑ j, L i j * b j) c) := by
    apply MvPolynomial.algHom_ext
    rintro (i | (i | i))
    · rw [AlgHom.comp_apply,aeval_X]
      change aeval (point a b c) (transform L (x i)) = _
      rw [transform_x]
      simp [x,point]
    · rw [AlgHom.comp_apply,aeval_X]
      change aeval (point a b c) (transform L (y i)) = _
      rw [transform_y]
      simp [y,point]
    · rw [AlgHom.comp_apply,aeval_X]
      change aeval (point a b c) (transform L (z r i)) = _
      rw [transform_z]
      simp [z,point]
  rw [← aeval_eq_eval,← AlgHom.comp_apply,he,aeval_eq_eval]

theorem vanish_restriction {P : EP r} (h : Good d P)
    (ho : ∀ R, Edge d R → form P R = 0)
    (ih : ∀ U : EP s, Good d U → Edge d U) (L : Fin r → Fin s → ℂ) :
    transform L P = 0 := by
  apply Fischer.definite
  rw [transform_adjoint]
  exact ho _ ((ih _ (h.transform L)).transform _)

theorem vanish_rank_one {P : EP 2} (h : Good d P)
    (ho : ∀ R, Edge d R → form P R = 0) : wedge 0 1 ∣ P := by
  unfold wedge x y
  apply minor_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
  intro v hv he
  let L : Fin 2 → Fin 1 → ℂ := fun i _ => v (.inl i)
  let a : Fin 1 → ℂ := fun _ => 1
  let b : Fin 1 → ℂ := fun _ => v (.inr (.inl 0)) / v (.inl 0)
  let c : Fin 2 → ℂ := fun i => v (.inr (.inr i))
  have hp : point (fun i => ∑ j, L i j * a j) (fun i => ∑ j, L i j * b j) c = v := by
    funext t
    rcases t with i | (i | i)
    · simp [point,L,a]
    · fin_cases i
      · simp [point,L,b]
        change v (.inl 0) * (v (.inr (.inl 0)) / v (.inl 0)) = v (.inr (.inl 0))
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ hv]
      · simp only [point,Sum.elim_inr,Sum.elim_inl,Fintype.sum_unique,L,b]
        change v (.inl 1) * (v (.inr (.inl 0)) / v (.inl 0)) = v (.inr (.inl 1))
        rw [← mul_div_assoc, mul_comm, ← he, mul_div_cancel_left₀ _ hv]
    · rfl
  rw [← hp,← eval_transform,vanish_restriction h ho (fun _ => good_one) L,map_zero]

theorem wedge_ne : wedge (r := 2) 0 1 ≠ 0 := by
  intro h
  have e := congrArg (eval (point ![1,0] ![0,1] 0)) h
  simp [wedge,x,y,point] at e

theorem good_two (d : ℕ) (P : EP 2) (h : Good d P) : Edge d P := by
  induction d generalizing P with
  | zero => exact .base _
  | succ d ih =>
    obtain ⟨Q,hQ,ho⟩ := Edge.residual (d+1) P
    have k : Good (d+1) Q := by simpa using h.sub hQ.good
    obtain ⟨R,rfl⟩ := vanish_rank_one k ho
    have hr := ih R (k.cancel_wedge wedge_ne)
    have hw := hr.wedge 0 1
    rw [mul_comm] at hw
    simpa using hQ.add hw

/-- For a triple, symbolic and ordinary powers coincide in displacement
coordinates. The number of coordinates is arbitrary. -/
theorem Good.edge {P : EP r} (h : Good d P) : Edge d P := by
  obtain ⟨Q,hQ,ho⟩ := Edge.residual d P
  have k : Good d Q := by simpa using h.sub hQ.good
  have hz : Q = 0 := by
    apply MvPolynomial.funext
    intro v
    let L : Fin r → Fin 2 → ℂ := fun i => ![v (.inl i),v (.inr (.inl i))]
    let c : Fin 2 → ℂ := fun i => v (.inr (.inr i))
    have hp : point (fun i => ∑ j, L i j * ![1,0] j) (fun i => ∑ j, L i j * ![0,1] j) c = v := by
      funext t
      rcases t with i | (i | i) <;> simp [point,L,c,Fin.sum_univ_two]
    rw [map_zero,← hp,← eval_transform,vanish_restriction k ho (good_two d) L,map_zero]
  simpa [hz] using hQ

end IsoComm.Three
