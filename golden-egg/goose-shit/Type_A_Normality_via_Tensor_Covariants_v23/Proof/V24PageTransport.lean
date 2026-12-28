import Proof.V24PageEdge

/-! # Transport of the filtration to an identified abutment -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {a : ℤ} {M : ModuleCat.{0} R} (e : C.D 0 a ≅ M)

abbrev filtration (p : ℤ) : Submodule R M := (C.F p a).map e.toLinearEquiv.toLinearMap

lemma filtration_anti : Antitone (C.filtration e) :=
  fun _ _ h => Submodule.map_mono (C.antitone a h)

lemma filtration_full {p : ℤ} (hp : p ≤ 0) : C.filtration e p = ⊤ := by
  rw [filtration,C.full hp,Submodule.map_top,LinearMap.range_eq_top]
  exact e.toLinearEquiv.surjective

lemma filtration_bot {m p : ℤ} (h : C.Bounded m) (hp : 0 ≤ p) (hm : m < p) :
    C.filtration e p = ⊥ := by
  rw [filtration,C.separated h hp hm,Submodule.map_bot]

abbrev successive (p : ℤ) :=
  C.filtration e p ⧸ (C.filtration e (p+1)).comap (C.filtration e p).subtype

def gradedEquiv (p : ℤ) : C.gr p a ≃ₗ[R] C.successive e p :=
  let s := (C.filtration e (p+1)).comap (C.filtration e p).subtype
  let u := e.toLinearEquiv.submoduleMap (C.F p a)
  quotientEquiv (C.grπ p a) (s.mkQ.comp u.toLinearMap)
    ((C.F (p+1) a).comap (C.F p a).subtype).mkQ_surjective
    (s.mkQ_surjective.comp u.surjective) (by
      intro z
      rw [C.gr_zero]
      change _ ↔ Submodule.Quotient.mk (u z) = (0 : C.successive e p)
      rw [Submodule.Quotient.mk_eq_zero]
      change _ ↔ e.toLinearEquiv z.val ∈ (C.F (p+1) a).map e.toLinearEquiv.toLinearMap
      rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply])

def gradedIso {m r p b : ℤ} (h : C.Bounded m) (hr : m < r) (hr' : 1 ≤ r) (ha : p+b = a) :
    (C.spectral.page r hr').X (p,b) ≅ ModuleCat.of R (C.successive e p) := by
  subst a
  exact C.convergenceIso h hr (p,b) hr' ≪≫ (C.gradedEquiv e p).toModuleIso

lemma filtered_map {C' : Couple R} {M' : ModuleCat.{0} R} (e' : C'.D 0 a ≅ M')
    (u : C.Hom C') (f : M ⟶ M')
    (he : ModuleCat.ofHom (u.D 0 a) ≫ e'.hom = e.hom ≫ f)
    {p : ℤ} {x : M} (hx : x ∈ C.filtration e p) : f x ∈ C'.filtration e' p := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨u.D 0 a y,u.memF hy,DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) y⟩

end Couple
end IsoComm.V23.Page
