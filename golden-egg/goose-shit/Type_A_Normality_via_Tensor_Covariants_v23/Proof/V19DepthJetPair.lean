import Proof.V19DepthJetTest

/-! # Field-valued points on a pair of interpolation charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open MvPolynomial
open scoped Polynomial
variable {n m : ℕ} {A : Type*} [CommRing A] {f g : R n m →+* A}

def vals (f : R n m →+* A) := fun i => f (px n i)
def poly (f : R n m →+* A) := Jet.poly (fun i => f (py n i))

lemma poly_eval (f : R n m →+* A) (i : Fin m) :
    (poly f).eval (vals f i) = f (evaluate n i) := by
  simp only [poly,Jet.poly_eval,vals,evaluate,map_sum,map_mul,map_pow]

lemma vals_test (a : Fin m → K n m) (F : (K n m)[X]) : vals (test a F) = a :=
  funext (test_px _ _)

lemma poly_test (a : Fin m → K n m) {F : (K n m)[X]} (hF : F.degree < m) :
    poly (test a F) = F := by
  simp only [poly,test_py,Jet.poly_eq hF]

structure Pair (f g : R n m →+* A) : Prop where
  constant : ∀ c : ℂ, f (C c) = g (C c)
  x : ∀ i, f (zx m i) = g (zx m i)
  y : ∀ i, f (zy m i) = g (zy m i)
  left : ∀ i, f (evaluate n i) = g (px n i)
  right : ∀ i, g (evaluate n i) = f (px n i)
  finj : Function.Injective f
  ginj : Function.Injective g

lemma Pair.swap (h : Pair f g) : Pair g f :=
  ⟨fun c => (h.constant c).symm,fun i => (h.x i).symm,fun i => (h.y i).symm,
    h.right,h.left,h.ginj,h.finj⟩

variable [IsDomain A]

lemma Pair.point (h : Pair f g) (φ : A →+* K n m) :
    Jet.Point (vals (φ.comp f)) (vals (φ.comp g)) (poly (φ.comp f)) (poly (φ.comp g)) := by
  exact Jet.specialization (vals f) (vals g) (fun i => f (py n i)) (fun i => g (py n i))
    (h.finj.comp (px_inj n m)) (fun i => (poly_eval f i).trans (h.left i))
      (fun i => (poly_eval g i).trans (h.right i)) φ

lemma Pair.right_test (h : Pair f g) (φ : A →+* K n m)
    {a b : Fin m → K n m} {F G : (K n m)[X]} (p : Jet.Point a b F G)
    (hφ : φ.comp f = test a F) : φ.comp g = test b G := by
  have hv : vals (φ.comp g) = b := by
    funext i
    change φ (g (px n i)) = _
    rw [← h.left,← RingHom.comp_apply,hφ,test_eval a F p.degreeF,p.values]
  have hv' := h.swap.point φ
  rw [hv,hφ,vals_test,poly_test _ p.degreeF] at hv'
  have he := p.eq_right hv'
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,← h.constant,← RingHom.comp_apply,hφ,test_C,test_C]

  · rintro ((i|i)|(j|j))
    · change φ (g (zx m i)) = test b G (zx m i)
      rw [← h.x,← RingHom.comp_apply,hφ,test_zx,test_zx]
    · change φ (g (zy m i)) = test b G (zy m i)
      rw [← h.y,← RingHom.comp_apply,hφ,test_zy,test_zy]
    · change vals (φ.comp g) j = test b G (px n j)
      rw [hv,test_px]
    · change φ (g (py n j)) = test b G (py n j)
      rw [test_py,he,poly,Jet.poly_coeff]
      rfl

end IsoComm.V19.Hilb.Curve
