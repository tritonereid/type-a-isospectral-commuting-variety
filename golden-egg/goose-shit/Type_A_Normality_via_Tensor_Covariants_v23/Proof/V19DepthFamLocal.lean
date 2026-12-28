import Proof.V19DepthFamBase

/-! # Checking equality of plane ideals on principal covers -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T : Type} [CommRing T]

attribute [local instance] MvPolynomial.algebraMvPolynomial

lemma plane_local (s : T) :
    IsLocalization.Away (C s : Plane T) (Plane (Localization.Away s)) := by
  unfold IsLocalization.Away
  rw [← Submonoid.map_powers]
  exact MvPolynomial.isLocalization _ _

lemma clear (s : T) (I : Ideal (Plane T)) (z : Plane T) :
    MvPolynomial.map (algebraMap T (Localization.Away s)) z ∈
      I.map (MvPolynomial.map (algebraMap T (Localization.Away s))) ↔
      ∃ d : ℕ, C s ^ d * z ∈ I := by
  have := plane_local s
  change algebraMap (Plane T) (Plane (Localization.Away s)) z ∈
    I.map (algebraMap (Plane T) (Plane (Localization.Away s))) ↔ _
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (C s))]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,h⟩
    exact ⟨d,h⟩
  · rintro ⟨d,h⟩
    exact ⟨_,⟨d,rfl⟩,h⟩

lemma local_le {s : Set T} (hs : Ideal.span s = ⊤) (I J : Ideal (Plane T))
    (he : ∀ a : s, I.map (MvPolynomial.map (algebraMap T (Localization.Away a.val))) ≤
      J.map (MvPolynomial.map (algebraMap T (Localization.Away a.val)))) : I ≤ J := by
  intro z hz
  let K : Ideal T :=
    { carrier := {r | C r * z ∈ J}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change C (x+y) * z ∈ J
        rw [map_add,add_mul]
        exact J.add_mem hx hy
      smul_mem' := fun r x hx => by
        change C (r*x) * z ∈ J
        rw [map_mul,mul_assoc]
        exact J.mul_mem_left _ hx }
  have ht : K = ⊤ := by
    by_contra hn
    obtain ⟨a,ha,hdis⟩ := Ideal.exists_disjoint_powers_of_span_eq_top s hs K hn
    obtain ⟨d,hd⟩ := (clear a J z).mp (he ⟨a,ha⟩ (Ideal.mem_map_of_mem _ hz))
    exact Set.disjoint_left.mp hdis (show a ^ d ∈ K by
      change C (a ^ d) * z ∈ J
      rwa [map_pow]) ⟨d,rfl⟩
  simpa using (show C (1 : T) * z ∈ J from (Ideal.eq_top_iff_one _).mp ht)

lemma Family.local_ext [Algebra ℂ T] {s : Set T} (hs : Ideal.span s = ⊤)
    {P Q : Family n T} (h : ∀ a : s, P.push (localMap a.val) = Q.push (localMap a.val)) :
    P = Q := by
  refine Family.ext (le_antisymm (local_le hs _ _ ?_) (local_le hs _ _ ?_)) ?_ ?_
  · exact fun a => (congrArg Family.I (h a)).le
  · exact fun a => (congrArg Family.I (h a)).ge
  · exact funext fun i => Localization.algebraMap_injective_of_span_eq_top _ hs
      (funext fun a => congrFun (congrArg Family.x (h a)) i)
  · exact funext fun i => Localization.algebraMap_injective_of_span_eq_top _ hs
      (funext fun a => congrFun (congrArg Family.y (h a)) i)

end Global
end IsoComm.V19.Hilb.Frame

