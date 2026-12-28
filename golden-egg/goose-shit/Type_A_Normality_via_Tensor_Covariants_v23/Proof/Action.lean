import Proof.Domain
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Conjugation and its extensions to the rational function field and normalization. -/
noncomputable section
open Matrix
namespace IsoComm
variable {n : ℕ}

def Xmat (n : ℕ) : Matrix (Fin n) (Fin n) (Coord n) :=
  Matrix.of fun i j => ⟨fun p => x p i j, Algebra.subset_adjoin (Or.inl ⟨i,j,rfl⟩ :
    (fun p : Param n => x p i j) ∈ generators n)⟩

def Ymat (n : ℕ) : Matrix (Fin n) (Fin n) (Coord n) :=
  Matrix.of fun i j => ⟨fun p => y p i j, Algebra.subset_adjoin (Or.inr (Or.inl ⟨i,j,rfl⟩) :
    (fun p : Param n => y p i j) ∈ generators n)⟩

def eigA (i : Fin n) : Coord n :=
  ⟨fun p => p.2.1 i, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)) :
    (fun p : Param n => p.2.1 i) ∈ generators n)⟩

def eigB (i : Fin n) : Coord n :=
  ⟨fun p => p.2.2 i, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)) :
    (fun p : Param n => p.2.2 i) ∈ generators n)⟩

def value (p : Param n) : Coord n →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : Param n => ℂ) p).comp (Coord n).val

def move (g : GL (Fin n) ℂ) (p : Param n) : Param n := (g⁻¹ * p.1,p.2)

lemma move_mul (g h : GL (Fin n) ℂ) (p : Param n) :
    move (g * h) p = move h (move g p) := by simp [move, mul_assoc]

lemma x_move (g : GL (Fin n) ℂ) (p : Param n) :
    x (move g p) = (g⁻¹).val * x p * g.val := by simp [x, move, mul_assoc]

lemma y_move (g : GL (Fin n) ℂ) (p : Param n) :
    y (move g p) = (g⁻¹).val * y p * g.val := by simp [y, move, mul_assoc]

lemma conj_entries (g : GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) (Coord n))
    (i j : Fin n) :
    (fun p : Param n => ((g⁻¹).val * (value p).mapMatrix M * g.val) i j) ∈ Coord n := by
  let c := algebraMap ℂ (Coord n)
  let B := c.mapMatrix (g⁻¹).val * M * c.mapMatrix g.val
  have eq : (fun p : Param n => ((g⁻¹).val * (value p).mapMatrix M * g.val) i j) =
      (B i j).val := by
    funext p
    change _ = ((value p).mapMatrix B) i j
    have hc (U : Matrix (Fin n) (Fin n) ℂ) : (value p).mapMatrix (c.mapMatrix U) = U := by
      ext a b
      exact (value p).commutes (U a b)
    unfold B
    rw [map_mul, map_mul, hc, hc]
  rw [eq]
  exact (B i j).property

theorem move_mem (g : GL (Fin n) ℂ) {f : Param n → ℂ} (hf : f ∈ Coord n) :
    f ∘ move g ∈ Coord n := by
  change f ∈ Algebra.adjoin ℂ (generators n) at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · simp only [Function.comp_def, x_move]
      exact conj_entries g (Xmat n) i j
    · simp only [Function.comp_def, y_move]
      exact conj_entries g (Ymat n) i j
    · exact (eigA i).property
    · exact (eigB i).property
  | algebraMap r => exact (Coord n).algebraMap_mem r
  | add _ _ _ _ h k => exact (Coord n).add_mem h k
  | mul _ _ _ _ h k => exact (Coord n).mul_mem h k

def actCoord (g : GL (Fin n) ℂ) : Coord n ≃ₐ[ℂ] Coord n where
  toFun f := ⟨f.val ∘ move g, move_mem g f.property⟩
  invFun f := ⟨f.val ∘ move g⁻¹, move_mem g⁻¹ f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext p
    change f.val (move g (move g⁻¹ p)) = _
    rw [← move_mul, inv_mul_cancel]
    simp [move]
  right_inv f := by
    apply Subtype.ext
    funext p
    change f.val (move g⁻¹ (move g p)) = _
    rw [← move_mul, mul_inv_cancel]
    simp [move]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Rat (n : ℕ) := FractionRing (Coord n)
abbrev Norm (n : ℕ) := integralClosure (Coord n) (Rat n)

def actRat (g : GL (Fin n) ℂ) : Rat n ≃ₐ[ℂ] Rat n :=
  IsFractionRing.algEquivOfAlgEquiv (actCoord g)

@[simp] lemma actRat_base (g : GL (Fin n) ℂ) (a : Coord n) :
    actRat g (algebraMap (Coord n) (Rat n) a) =
    algebraMap (Coord n) (Rat n) (actCoord g a) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _

lemma actRat_integral (g : GL (Fin n) ℂ) {z : Rat n} (hz : IsIntegral (Coord n) z) :
    IsIntegral (Coord n) (actRat g z) :=
  hz.map_of_comp_eq (actCoord g).toRingEquiv.toRingHom (actRat g).toRingEquiv.toRingHom
    (RingHom.ext fun a => (actRat_base g a).symm)


lemma actRat_one (z : Rat n) : actRat 1 z = z := by
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (Coord n) z
  have ho (a : Coord n) : actCoord 1 a = a := by
    apply Subtype.ext
    funext p
    change a.val (move 1 p) = _
    simp [move]
  rw [← h, map_div₀, actRat_base, actRat_base, ho, ho]

lemma actRat_mul (g h : GL (Fin n) ℂ) (z : Rat n) :
    actRat (g*h) z = actRat g (actRat h z) := by
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (Coord n) z
  have hm (a : Coord n) : actCoord (g*h) a = actCoord g (actCoord h a) := by
    apply Subtype.ext
    funext p
    change a.val (move (g*h) p) = _
    rw [move_mul]
    rfl
  simp only [← he, map_div₀, actRat_base, hm]

def actNorm (g : GL (Fin n) ℂ) : Norm n ≃ₐ[ℂ] Norm n where
  toFun z := ⟨actRat g z.val, actRat_integral g z.property⟩
  invFun z := ⟨actRat g⁻¹ z.val, actRat_integral g⁻¹ z.property⟩
  left_inv z := by
    apply Subtype.ext
    change actRat g⁻¹ (actRat g z.val) = _
    rw [← actRat_mul, inv_mul_cancel, actRat_one]
  right_inv z := by
    apply Subtype.ext
    change actRat g (actRat g⁻¹ z.val) = _
    rw [← actRat_mul, mul_inv_cancel, actRat_one]
  map_mul' a b := Subtype.ext (map_mul (actRat g) a.val b.val)
  map_add' a b := Subtype.ext (map_add (actRat g) a.val b.val)
  map_smul' c z := Subtype.ext (map_smul (actRat g) c z.val)

def rho (n : ℕ) : GL (Fin n) ℂ →* (Norm n ≃ₐ[ℂ] Norm n) where
  toFun := actNorm
  map_one' := AlgEquiv.ext fun z => Subtype.ext (actRat_one z.val)
  map_mul' g h := AlgEquiv.ext fun z => Subtype.ext (actRat_mul g h z.val)

lemma rho_base (g : GL (Fin n) ℂ) (a : Coord n) :
    rho n g (algebraMap (Coord n) (Norm n) a) =
    algebraMap (Coord n) (Norm n) (actCoord g a) :=
  Subtype.ext (actRat_base g a)

end IsoComm
