import Proof.V19DepthSmoothPoint
import Proof.V19DepthSmoothEuler
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Lifting a tangent Euler derivation to the presentation algebra -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

variable {k A P : Type*} [Field k] [CommRing A] [CommRing P] [Algebra k A] [Algebra k P]

lemma decompose (p : Ideal A) [IsNoetherianRing A] [Module.Projective A Ω[A⁄k]]
    (δ : Derivation k A p) :
    ∃ (t : ℕ) (v : Fin t → p) (d : Fin t → Derivation k A A),
      ∀ a : A, (δ a).val = ∑ i, (v i).val * d i a := by
  obtain ⟨t,g,hg⟩ := Module.Finite.exists_fin' A p
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g δ.liftKaehlerDifferential hg
  let v (i : Fin t) := g (Pi.single i 1)
  refine ⟨t,v,fun i => ((LinearMap.proj i).comp s).compDer (D k A),fun a => ?_⟩
  let z := s (D k A a)
  have hz : (∑ i, z i • (Pi.single i (1 : A) : Fin t → A)) = z := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have h : g z = δ a := by
    rw [show g z = (g.comp s) (D k A a) from rfl,hs,Derivation.liftKaehlerDifferential_comp_D]
  rw [← h,← hz,map_sum,Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul]
    exact mul_comm _ _

variable [Algebra P A] [IsScalarTower k P A] [Module.Projective P Ω[P⁄k]]
    (π : Function.Surjective (algebraMap P A))
include π

lemma lift_der (d : Derivation k A A) :
    ∃ e : Derivation k P P, ∀ x, algebraMap P A (e x) = d (algebraMap P A x) := by
  let D' := d.compAlgebraMap P
  obtain ⟨e,he⟩ := Module.projective_lifting_property (Algebra.linearMap P A)
    D'.liftKaehlerDifferential π
  refine ⟨e.compDer (D k P),fun x => ?_⟩
  change ((Algebra.linearMap P A).comp e) (D k P x) = D' x
  rw [he,Derivation.liftKaehlerDifferential_comp_D]

abbrev upstairs (P : Type*) [CommRing P] [Algebra P A] (f : A →ₐ[k] k) :=
  Ideal.comap (algebraMap P A) (point f)

theorem equations [IsNoetherianRing A] [IsNoetherianRing P] [CharZero k]
    [Module.Projective A Ω[A⁄k]] (f : A →ₐ[k] k)
    (x : P) (hx : x ∈ RingHom.ker (algebraMap P A)) (hx' : x ∈ upstairs P f ^ 2) :
    x ∈ upstairs P f * RingHom.ker (algebraMap P A) := by
  obtain ⟨δ,hδ⟩ := lift_point f
  obtain ⟨t,v,d,hd⟩ := decompose _ δ
  choose b hb using fun i => π (v i).val
  choose e he using fun i => lift_der π (d i)
  let E : Derivation k P P := ∑ i, b i • e i
  have eval (u : P) : E u = ∑ i, b i * e i u := by
    let l : Derivation k P P →ₗ[P] P :=
      ⟨⟨fun D => D u,fun _ _ => rfl⟩,fun _ _ => rfl⟩
    change l (∑ i, b i • e i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  apply euler_cut E (upstairs P f) (RingHom.ker (algebraMap P A)) _ _ x hx hx'
  · intro y hy
    rw [← Ideal.comap_map_of_surjective' (algebraMap P A) π,Ideal.map_pow,
      upstairs,Ideal.map_comap_of_surjective _ π,Ideal.mem_comap,map_sub]
    rw [eval,map_sum]
    simp only [map_mul,hb,he,← hd]
    exact hδ _ hy
  · intro y hy
    rw [eval]
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_mul
    · rw [upstairs,Ideal.mem_comap,hb]
      exact (v i).property
    · rw [RingHom.mem_ker,he,RingHom.mem_ker.mp hy,map_zero]

end IsoComm.V19.Hilb.Smooth
