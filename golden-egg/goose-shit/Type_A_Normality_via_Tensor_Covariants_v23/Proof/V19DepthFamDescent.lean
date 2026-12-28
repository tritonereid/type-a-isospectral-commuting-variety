import Proof.V19DepthFamLocal

/-! # Effective descent for plane ideals on finite principal covers -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
    [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

abbrev pm (f : T →ₐ[ℂ] B) : Plane T →+* Plane B := MvPolynomial.map f.toRingHom

lemma pm_comp (f : T →ₐ[ℂ] B) (g : B →ₐ[ℂ] D) (z : Plane T) :
    pm g (pm f z) = pm (g.comp f) z := MvPolynomial.map_map f.toRingHom g.toRingHom z

namespace Compatible

variable {s : Set T} {P : ∀ i : s, Family n (Localization.Away i.val)}
    (h : Compatible s P)

include h in
lemma clear_neighbor (i j : s) (z : Plane T)
    (hz : pm (localMap i.val) z ∈ (P i).I) :
    ∃ d : ℕ, pm (localMap j.val) (C i.val ^ d * z) ∈ (P j).I := by
  let f := localMap j.val
  let g := away i.val f
  let u := localMap (f i.val)
  have e := congrArg Family.I (h i j g u (away_comp _ _))
  have hz' : pm g (pm (localMap i.val) z) ∈ ((P i).push g).I :=
    Ideal.mem_map_of_mem _ hz
  rw [pm_comp,show g.comp (localMap i.val) = u.comp f from away_comp _ _,← pm_comp,e] at hz'
  obtain ⟨d,hd⟩ := (clear (f i.val) (P j).I (pm f z)).mp hz'
  refine ⟨d,?_⟩
  rw [map_mul,map_pow,MvPolynomial.map_C]
  exact hd

def globalIdeal (P : ∀ i : s, Family n (Localization.Away i.val)) : Ideal (Plane T) :=
  ⨅ i, (P i).I.comap (pm (localMap i.val))

include h in
lemma uniform (hs : s.Finite) (i : s) (z : Plane T)
    (hz : pm (localMap i.val) z ∈ (P i).I) :
    ∃ d : ℕ, C i.val ^ d * z ∈ globalIdeal P := by
  let := hs.fintype
  choose d hd using fun j : s => h.clear_neighbor i j z hz
  let r := Finset.univ.sup d
  refine ⟨r,Ideal.mem_iInf.mpr fun j => ?_⟩
  have hle : d j ≤ r := Finset.le_sup (f := d) (Finset.mem_univ j)
  rw [show C (σ := Fin 2) i.val ^ r * z =
    C i.val ^ (r-d j) * (C i.val ^ d j * z) by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hle]]
  exact Ideal.mul_mem_left _ _ (hd j)

attribute [local instance] MvPolynomial.algebraMvPolynomial

include h in
lemma glue_ideal (hs : s.Finite) (i : s) :
    (globalIdeal P).map (pm (localMap i.val)) = (P i).I := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (iInf_le _ i)) ?_
  intro y hy
  have := plane_local i.val
  obtain ⟨r,z,hz⟩ := IsLocalization.Away.surj (C i.val : Plane T) y
  have hm : pm (localMap i.val) z ∈ (P i).I := by
    change algebraMap (Plane T) (Plane (Localization.Away i.val)) z ∈ _
    rw [← hz]
    exact Ideal.mul_mem_right _ _ hy
  obtain ⟨d,hd⟩ := h.uniform hs i z hm
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Plane (Localization.Away i.val)) (C i.val : Plane T)
  apply (Ideal.mul_unit_mem_iff_mem _ (hu.pow r)).mp
  rw [hz]
  exact (clear i.val (globalIdeal P) z).mpr ⟨d,hd⟩

end Compatible

end Global
end IsoComm.V19.Hilb.Frame

