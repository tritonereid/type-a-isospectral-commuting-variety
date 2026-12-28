import Proof.V19DepthAlternant

/-!
# Flatness of powers of the alternant ideal in the ordered plane

One original row contributes the same factor ∏gⱼ in each determinant.
The d-th power of the alternant ideal therefore identifies with the
one-row determinant piece by multiplication by (∏gⱼ)^d.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Alternant
open MvPolynomial Chart Chart.Row Depth
variable {m d e : ℕ} {p q : Coeff m} {P : PolyR m 1}

lemma map_det {A T : Type*} [CommRing A] [CommRing T] (f : A →+* T)
    (x y : Fin m → A) (a b : Fin m → ℕ) :
    f (det x y a b) = det (fun j => f (x j)) (fun j => f (y j)) a b := by
  rw [det,det,f.map_det]
  congr 1
  ext i j : 1
  simp

def J (m : ℕ) : Ideal (Coeff m) := alt first second

def factor (m : ℕ) : PolyR m 1 := ∏ j, v 0 j

def lift (d : ℕ) (p : Coeff m) := factor m ^ d * includeCoeff 1 p

lemma lift_add (d : ℕ) (p q : Coeff m) : lift d (p+q) = lift d p + lift d q := by
  rw [lift,lift,lift,map_add,mul_add]

lemma lift_mul (d e : ℕ) (p q : Coeff m) : lift (d+e) (p*q) = lift d p * lift e q := by
  rw [lift,lift,lift,map_mul,pow_add,mul_mul_mul_comm]

lemma lift_scalar (d : ℕ) (p q : Coeff m) :
    lift d (p*q) = includeCoeff 1 p * lift d q := by
  rw [lift,lift,map_mul,mul_left_comm]

def ev (m : ℕ) : PolyR m 1 →ₐ[ℂ] Coeff m := aeval (Sum.elim (fun _ => 1) X)

lemma ev_lift (p : Coeff m) (d : ℕ) : ev m (lift d p) = p := by
  have he : (ev m).comp (includeCoeff 1) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,includeCoeff,rename_X,ev,aeval_X]
    rfl
  have hf : ev m (factor m) = 1 := by
    rw [factor,map_prod]
    exact Finset.prod_eq_one fun i _ => aeval_X _ _
  rw [lift,map_mul,map_pow,hf,one_pow,one_mul,← AlgHom.comp_apply,he]
  rfl

lemma lift_injective (m d : ℕ) : Function.Injective (lift d (m:=m)) := by
  intro p q h
  rw [← ev_lift p d,← ev_lift q d,h]

lemma lift_det (rows : Fin m → Fin 1) (a b : Fin m → ℕ) :
    lift 1 (det first second a b) = detTerm rows a b := by
  have he : includeCoeff 1 (det first second a b) =
      det (Row.x (r:=1)) Row.y a b := by
    simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,include_first,include_second]
      using map_det (includeCoeff 1).toRingHom first second a b
  rw [lift,he,pow_one,factor,det,← Matrix.det_mul_row]
  unfold detTerm
  congr 1
  ext i j : 1
  change v (r:=1) 0 j * (Row.x j ^ a i * Row.y j ^ b i) = v (rows i) j * Row.x j ^ a i * Row.y j ^ b i
  rw [Subsingleton.elim (rows i) 0,mul_assoc]

lemma lift_gen (hp : p ∈ J m) : Generated 1 (lift 1 p) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    unfold minor
    rw [lift_det (fun _ => 0)]
    exact .term _ _ _
  | zero => simp only [lift,map_zero,mul_zero]; exact .zero _
  | add _ _ _ _ hg hh => rw [lift_add]; exact hg.add hh
  | smul r _ _ hg =>
    rw [smul_eq_mul,lift_scalar]
    exact (coeff_generated r).mul hg

lemma lift_gen_pow (hp : p ∈ J m ^ d) : Generated d (lift d p) := by
  induction d generalizing p with
  | zero => simpa only [lift,pow_zero,one_mul] using (coeff_generated (r:=1) p)
  | succ d ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp (C:=fun p => Generated (d+1) (lift (d+1) p))
      (fun p hp q hq => ?_) (fun _ _ h g => ?_)
    · rw [lift_mul]
      exact (ih hp).mul (lift_gen hq)
    · rw [lift_add]
      exact h.add g

lemma gen_lift (h : Generated d P) : ∃ p ∈ J m ^ d, lift d p = P := by
  induction h with
  | zero d => exact ⟨0,zero_mem _,by simp [lift]⟩
  | const c => exact ⟨C c,by simp [Ideal.one_eq_top],by simp [lift,includeCoeff]⟩
  | add _ _ h g =>
    obtain ⟨p,hp,rfl⟩ := h
    obtain ⟨q,hq,rfl⟩ := g
    exact ⟨p+q,add_mem hp hq,lift_add _ _ _⟩
  | x i _ h =>
    obtain ⟨p,hp,rfl⟩ := h
    refine ⟨first i * p,Ideal.mul_mem_left _ _ hp,?_⟩
    rw [lift_scalar,include_first,mul_comm]; rfl
  | y i _ h =>
    obtain ⟨p,hp,rfl⟩ := h
    refine ⟨second i * p,Ideal.mul_mem_left _ _ hp,?_⟩
    rw [lift_scalar,include_second,mul_comm]; rfl
  | det rows a b _ h =>
    obtain ⟨p,hp,rfl⟩ := h
    refine ⟨p * det first second a b,?_,?_⟩
    · rw [pow_succ]
      exact Ideal.mul_mem_mul hp (det_mem first second a b)
    · rw [lift_mul,lift_det rows]

def liftLinear (m d : ℕ) : ↥(J m ^ d) →ₗ[V19.Y m] marked m 1 d 0 where
  toFun p := ⟨lift d p.val,lift_gen_pow p.property,fun i => Fin.elim0 i⟩
  map_add' p q := Subtype.ext (lift_add _ _ _)
  map_smul' r p := by
    apply Subtype.ext
    change lift d (r • p.val) = r • lift d p.val
    rw [y_smul,Row.smul_eq,ysmulCoeff,lift_scalar]

def lineEquiv (m d : ℕ) : ↥(J m ^ d) ≃ₗ[V19.Y m] marked m 1 d 0 :=
  LinearEquiv.ofBijective (liftLinear m d)
    ⟨fun _ _ h => Subtype.ext (lift_injective m d (congrArg Subtype.val h)),fun P => by
      obtain ⟨p,hp,he⟩ := gen_lift P.property.1
      exact ⟨⟨p,hp⟩,Subtype.ext he⟩⟩

theorem line_flat (m d : ℕ) : Module.Flat (V19.Y m) ↥(J m ^ d) := by
  let := base_projective m 1 d
  exact Module.Flat.of_linearEquiv (lineEquiv m d)

end IsoComm.V19.Hilb.Alternant
