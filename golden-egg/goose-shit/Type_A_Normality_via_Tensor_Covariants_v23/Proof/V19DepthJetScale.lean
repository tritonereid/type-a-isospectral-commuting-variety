import Proof.V19DepthJetSlope

/-!
# Reciprocal scaling of the inverse interpolants

At repeated support points the semisimple part is fixed and the
nilpotent part of the first coordinate is multiplied by a scalar.
The two transition polynomials become polynomial families in reciprocal
parameters, even with several different support points.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k] {m : ℕ} {a b : Fin m → k} {E F G : k[X]}

lemma linear_comp (E F G : k[X]) (u : k) :
    (linear E G u).comp F = linear (E.comp F) (G.comp F) u := by
  simp only [linear,add_comp,mul_comp,C_comp,sub_comp]

lemma linear_inv (E : k[X]) {t : k} (ht : t ≠ 0) :
    linear E (linear E X t) t⁻¹ = X := by
  simp [linear,← mul_assoc,← map_mul,ht]

lemma linear_congr {A B D E F : k[X]} (hA : D ∣ A - B) (hE : D ∣ E - F) (u : k) :
    D ∣ linear A E u - linear B F u := by
  rw [show linear A E u - linear B F u =
      (1 - C u) * (A - B) + C u * (E - F) by unfold linear; ring]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hE _)

lemma trans {A B D E : k[X]} (hA : D ∣ A - B) (hB : D ∣ B - E) : D ∣ A - E := by
  simpa using dvd_add hA hB

theorem inverse_scaled (hE : ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i))
    (hF : ∀ i, F.eval (a i) = b i) (hG : charpoly a ∣ G.comp F - X)
    {t : k} (ht : t ≠ 0) :
    charpoly a ∣ (backward b E G t⁻¹).comp (forward a E F t) - X := by
  let L := linear (E.comp F) X t
  have hFo := forward_eval hE hF t
  have hG' : charpoly a ∣ G.comp (forward a E F t) - L := by
    refine trans (left_comp (dvd_modByMonic_sub (F.comp L) _) G) ?_
    have he := right_comp hG (linear_eval hE hF t)
    rwa [comp_assoc,X_comp] at he
  refine trans (right_comp (dvd_modByMonic_sub (linear E G t⁻¹) _) hFo) ?_
  rw [linear_comp]
  have h := linear_congr (vanishing_composite hE hFo hF) hG' t⁻¹
  dsimp only [L] at h
  rwa [linear_inv _ ht] at h

lemma exists_e (hG : charpoly a ∣ G.comp F - X) (hF : ∀ i, F.eval (a i) = b i) :
    ∃ E : k[X], ∀ i, (X - C (b i))^(m+2) ∣ E - C (a i) := by
  obtain ⟨E,hE⟩ := interpolate (Set.range b) (Set.finite_range b)
    (fun y => G.eval y) (m+2)
  refine ⟨E,fun i => ?_⟩
  have he := apply_eq hG i
  rw [eval_comp,hF,eval_X] at he
  simpa only [he] using hE (b i) (Set.mem_range_self _)

end IsoComm.V19.Hilb.Curve.Jet
