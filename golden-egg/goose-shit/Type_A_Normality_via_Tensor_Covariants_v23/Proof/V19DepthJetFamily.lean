import Proof.V19DepthJetScale

/-! # Polynomial families of interpolants -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve.Jet
open Polynomial
variable {k : Type*} [Field k] {m : ℕ} {a b : Fin m → k} {E F G : k[X]}

def Parametric (H : k[X] → k) :=
  ∀ P : k[X][X], ∃ Q : k[X], ∀ t : k, Q.eval t = H (P.map (evalRingHom t))

lemma Parametric.const (x : k) : Parametric (fun _ : k[X] => x) := by
  exact fun _ => ⟨C x,fun _ => eval_C⟩

lemma Parametric.coeff (i : ℕ) : Parametric (fun F : k[X] => F.coeff i) := by
  exact fun P => ⟨P.coeff i,fun t => (Polynomial.coeff_map (p:=P) (evalRingHom t) i).symm⟩

variable {H U : k[X] → k}

lemma Parametric.add (hH : Parametric H) (hU : Parametric U) :
    Parametric (fun F => H F + U F) := by
  intro P
  obtain ⟨Q,hQ⟩ := hH P
  obtain ⟨R,hR⟩ := hU P
  exact ⟨Q+R,fun t => by rw [eval_add,hQ,hR]⟩

lemma Parametric.mul (hH : Parametric H) (hU : Parametric U) :
    Parametric (fun F => H F * U F) := by
  intro P
  obtain ⟨Q,hQ⟩ := hH P
  obtain ⟨R,hR⟩ := hU P
  exact ⟨Q*R,fun t => by rw [eval_mul,hQ,hR]⟩

lemma map_const (F : k[X]) (t : k) : (F.map C).map (evalRingHom t) = F := by
  have he : (evalRingHom t).comp C = RingHom.id k := RingHom.ext fun _ => eval_C
  rw [map_map,he,map_id]

def family (E G : k[X]) : k[X][X] :=
  E.map C + C X * (G.map C - E.map C)

lemma map_family (E G : k[X]) (t : k) :
    (family E G).map (evalRingHom t) = linear E G t := by
  rw [family,Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_sub,
    map_const,map_const,show evalRingHom t X = t from eval_X]
  rfl

lemma Parametric.forward_path (hH : Parametric H) (a : Fin m → k) (E F : k[X]) :
    ∃ Q : k[X], ∀ t : k, Q.eval t = H (forward a E F t) := by
  obtain ⟨Q,hQ⟩ := hH ((F.map C).comp (family (E.comp F) X) %ₘ (charpoly a).map C)
  refine ⟨Q,fun t => ?_⟩
  rw [hQ,map_modByMonic _ ((monic a).map C),map_comp,map_family,map_const,map_const]
  rfl

lemma Parametric.backward_path (hH : Parametric H) (b : Fin m → k) (E G : k[X]) :
    ∃ Q : k[X], ∀ t : k, Q.eval t = H (backward b E G t) := by
  obtain ⟨Q,hQ⟩ := hH (family E G %ₘ (charpoly b).map C)
  refine ⟨Q,fun t => ?_⟩
  rw [hQ,map_modByMonic _ ((monic b).map C),map_family,map_const]
  rfl

end IsoComm.V19.Hilb.Curve.Jet
