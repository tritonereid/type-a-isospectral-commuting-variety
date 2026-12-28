import Proof.V19DepthJetFamily

/-!
# Vanishing on the overlap of the curvilinear fibers

Suppose two polynomial functions of interpolants transform by the
product of the first derivatives at a nonempty set of repeated support
points. Then the first function vanishes on the common fiber.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k] {m : ℕ} {a b : Fin m → k} {F G : k[X]}

structure Point (a b : Fin m → k) (F G : k[X]) : Prop where
  degreeF : F.degree < m
  degreeG : G.degree < m
  values : ∀ i, F.eval (a i) = b i
  inverse : charpoly a ∣ G.comp F - X

lemma Point.backward (h : Point a b F G) (i : Fin m) : G.eval (b i) = a i := by
  have he := apply_eq h.inverse i
  rwa [eval_comp,h.values,eval_X] at he

lemma Point.scale (h : Point a b F G) {E : k[X]}
    (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i)) {t : k} (ht : t ≠ 0) :
    Point a b (forward a E F t) (Jet.backward b E G t⁻¹) := by
  refine ⟨?_,?_,forward_eval hE h.values t,inverse_scaled hE h.values h.inverse ht⟩
  · rw [← degree a]
    exact degree_modByMonic_lt _ (monic a)
  · rw [← degree b]
    exact degree_modByMonic_lt _ (monic b)

theorem vanish [Infinite k] (h : Point a b F G) (D : Finset (Fin m)) (hD : D.Nonempty)
    (hr : ∀ i ∈ D, Repeated a i) (H U : k[X] → k)
    (hH : Parametric H) (hU : Parametric U)
    (he : ∀ P Q : k[X], Point a b P Q →
      U Q = H P * ∏ i ∈ D, (derivative P).eval (a i)) : H F = 0 := by
  obtain ⟨E,hE⟩ := exists_e h.inverse h.values
  obtain ⟨p,hp⟩ := hH.forward_path a E F
  obtain ⟨q,hq⟩ := hU.backward_path b E G
  let d := ∏ i ∈ D, (derivative F).eval (a i)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (hr i hi).nonzero h.inverse
  have hz : p * C d = 0 := by
    apply opposite _ q (Finset.card_pos.mpr hD)
    intro t ht
    have eq := Finset.prod_congr (s₁:=D) rfl
      (fun i hi => forward_deriv hE h.values t (hr i hi))
    rw [hq,he _ _ (h.scale hE ht),eq,Finset.prod_mul_distrib,Finset.prod_const,
      eval_mul,hp,eval_C]
    exact mul_left_comm _ _ _
  have pz := (mul_eq_zero.mp hz).resolve_right (mt C_eq_zero.mp hd)
  have h1 := hp 1
  rwa [pz,eval_zero,forward_one a E h.degreeF,eq_comm] at h1

end IsoComm.V19.Hilb.Curve.Jet
