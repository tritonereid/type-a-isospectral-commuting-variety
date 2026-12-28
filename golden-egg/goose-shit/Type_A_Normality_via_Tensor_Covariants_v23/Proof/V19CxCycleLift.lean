import Proof.V19CxMaps
import Proof.V19CxFlabbyCube

/-! Lifting a cocycle through a quotient of cubes. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open Cx

variable {R : Type} [CommRing R] {t d : ℕ} {C : Cube R t} {j : Fin t}

variable {B A : Cube R t} (f : A.Hom B) (g : B.Hom C)

lemma primitive (hf : ∀ d, Function.Injective (f.degree d))
    (hex : ∀ d, Function.Exact (f.degree d) (g.degree d))
    (hA : Exact A) (hB : Exact B) (x : C.Term (d+1))
    (hd : C.d (d+1) x = 0) (y : B.Term (d+1)) (hy : g.degree (d+1) y = x) :
    ∃ z : B.Term d, C.d d (g.degree d z) = x := by
  obtain ⟨u,hu⟩ := (hex _ (B.d _ y)).mp (by rw [← g.comm,hy,hd])
  have e : A.d _ u = 0 := by
    apply hf
    rw [← f.comm,hu,B.d_d,map_zero]
  obtain ⟨v,hv⟩ := hA _ u e
  obtain ⟨z,hz⟩ := hB _ (y - f.degree _ v) (by rw [map_sub,f.comm,hv,hu,sub_self])
  refine ⟨z,?_⟩
  rw [g.comm,hz,map_sub,hy,(hex _ _).mpr ⟨v,rfl⟩,sub_zero]

theorem exact_quotient (hf : ∀ d, Function.Injective (f.degree d))
    (hex : ∀ d, Function.Exact (f.degree d) (g.degree d))
    (hg : ∀ d, Function.Surjective (g.degree (d+1)))
    (hA : Exact A) (hB : Exact B) : Exact C := by
  intro d x hd
  obtain ⟨y,hy⟩ := hg _ x
  obtain ⟨z,hz⟩ := primitive f g hf hex hA hB x hd y hy
  exact ⟨_,hz⟩

end IsoComm.V19.Cech.Direct

