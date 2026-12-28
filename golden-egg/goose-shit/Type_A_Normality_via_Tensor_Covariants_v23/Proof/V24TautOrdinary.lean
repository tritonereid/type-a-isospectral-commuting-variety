import Proof.V24TautBicomplex
import Proof.V19CxMaps

/-! # Čech indexing of a cube with the empty face omitted -/

noncomputable section
namespace IsoComm.V23.Taut
open CategoryTheory V19.Cx
variable {A : Type} [CommRing A] {t : ℕ}

def ordinary (C : Cube A t) : Bicomplex.Cplx A :=
  CochainComplex.of (fun i => ModuleCat.of A (C.Term (i+1)))
    (fun i => ModuleCat.ofHom (C.d (i+1)))
    (fun i => ModuleCat.hom_ext (LinearMap.ext (C.d_d (i+1))))

lemma ordinary_d (C : Cube A t) (i : ℕ) :
    (ordinary C).d i (i+1) = ModuleCat.ofHom (C.d (i+1)) := by
  dsimp only [ordinary,CochainComplex.of]
  rw [CochainComplex.of_d]

def ordinaryMap {C B : Cube A t} (φ : C.Hom B) : ordinary C ⟶ ordinary B where
  f n := ModuleCat.ofHom (φ.degree (n+1))
  comm' := by
    intro i j h
    change i + 1 = j at h
    subst j
    rw [ordinary_d,ordinary_d]
    exact ModuleCat.hom_ext (LinearMap.ext (φ.comm _))

end IsoComm.V23.Taut
