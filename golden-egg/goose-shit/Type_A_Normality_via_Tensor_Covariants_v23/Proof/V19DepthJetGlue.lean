import Proof.V19DepthJetGeneric

/-!
# Gluing obstruction for a pair of interpolation charts

The obstruction concerns the product over the nonrepresentatives, with
one factor of the divided difference for each. This is the transition
law of the degree-r class obtained from regular sequences of length r.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open scoped Polynomial
variable {n m : ℕ} {A : Type*} [CommRing A] [IsDomain A] {f g : R n m →+* A}

def Lifts (f : R n m →+* A) :=
  ∀ φ : R n m →+* K n m, φ (jac n m) ≠ 0 → ∃ Φ : A →+* K n m, Φ.comp f = φ

def weight (n : ℕ) (rep : Fin m → Fin m) (D : Finset (Fin m)) : R n m :=
  ∏ i ∈ D, diff n i (rep i)

def Glued (f g : R n m →+* A) (rep : Fin m → Fin m) (D : Finset (Fin m)) (H U : R n m) :=
  ∀ Φ : A →+* K n m, (∀ i ∈ D, Φ (f (dx n rep i)) = 0) →
    Φ (g U) = Φ (f (H * weight n rep D))

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

omit [IsDomain A] in
lemma Pair.diff_dx (h : Pair f g) (i : Fin m) :
    f (diff n i (rep i)) * f (dx n rep i) = g (dx n rep i) := by
  rw [dx,← map_mul,diff_mul,map_sub,h.left,h.left,map_sub]

lemma Pair.inverse_weight (h : Pair f g) (hr : ∀ i ∈ D, rep i ∉ D) :
    f (weight n rep D) * g (weight n rep D) = 1 := by
  rw [weight,map_prod,map_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi => ?_
  have hne : g (dx n rep i) ≠ 0 := by
    rw [dx,map_sub,sub_ne_zero]
    exact (h.ginj.comp (px_inj n m)).ne (fun e => hr i hi (e ▸ hi))
  apply mul_right_cancel₀ hne
  rw [mul_assoc,h.swap.diff_dx,h.diff_dx,one_mul]

lemma Glued.symm {H U : R n m} (h : Pair f g) (hr : ∀ i ∈ D, rep i ∉ D)
    (he : Glued f g rep D H U) : Glued g f rep D U H := by
  intro Φ hΦ
  have hh := he Φ (by
    intro i hi
    rw [← h.swap.diff_dx,map_mul,hΦ i hi,mul_zero])
  rw [map_mul,map_mul,hh,← map_mul,f.map_mul,mul_assoc,h.inverse_weight rep D hr,mul_one]

lemma test_weight {a : Fin m → K n m} {F : (K n m)[X]} (hF : F.degree < m)
    (ha : ∀ i ∈ D, a i = a (rep i)) :
    test a F (weight n rep D) = ∏ i ∈ D, (Polynomial.derivative F).eval (a i) := by
  rw [weight,map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [test_diff a F hF (ha i hi),ha i hi]

theorem Pair.vanish (h : Pair f g) (hl : Lifts f)
    (hD : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    {H U : R n m} (he : Glued f g rep D H U) : closeX rep D n H = 0 := by
  let φ := generic rep D n
  let a := vals φ
  obtain ⟨Φ,hΦ⟩ := hl φ (generic_jac rep D n)
  have hpt := h.point Φ
  rw [hΦ] at hpt
  have ha : ∀ i ∈ D, a i = a (rep i) := generic_values rep D n hr
  have hrep : ∀ i ∈ D, Jet.Repeated a i := fun i hi =>
    ⟨rep i,fun hh => hr i hi (hh.symm ▸ hi),(ha i hi).symm⟩
  apply embed_zero.mp
  change φ H = 0
  rw [show φ = test a (poly φ) from generic_test rep D n]
  refine Jet.vanish hpt D hD hrep _ _ (parametric_test a H)
    (parametric_test (vals (Φ.comp g)) U) ?_
  intro P Q hp
  obtain ⟨Ψ,hΨ⟩ := hl _ (test_jac hp)
  have hΨ' := h.right_test Ψ hp hΨ
  have hg := he Ψ (by
    intro i hi
    rw [← RingHom.comp_apply,hΨ,dx,map_sub,test_px,test_px,sub_eq_zero]
    exact ha i hi)
  rw [← RingHom.comp_apply,hΨ',← RingHom.comp_apply,hΨ,map_mul,
    test_weight rep D hp.degreeF ha] at hg
  exact hg

end IsoComm.V19.Hilb.Curve
