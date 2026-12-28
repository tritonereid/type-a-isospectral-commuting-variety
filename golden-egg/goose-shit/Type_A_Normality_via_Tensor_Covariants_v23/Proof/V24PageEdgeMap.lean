import Proof.V24PageEdge

/-! # Naturality of an identified edge injection -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

variable {m p a : ℤ}
  (h : C.Bounded m) (hp : 0 ≤ p) (hc : C.Concentrated p a)
  (hv : ∀ q, Subsingleton (C.E q (a-1)))
  {X Y Z : ModuleCat.{0} R}

def edgeHom : C.D 0 a ⟶ C.E p a :=
  ModuleCat.ofHom (C.edge h hp hc hv)

instance edgeHom_mono : Mono (C.edgeHom h hp hc hv) :=
  (ModuleCat.mono_iff_injective _).mpr (C.edge_injective h hp hc hv)

lemma edge_map (u : C.Hom C) (e : C.D 0 a ≅ X) (d : C.E p a ≅ Y) (l : Y ⟶ Z)
    (f : X ⟶ X) (g : Y ⟶ Y) (v : Z ⟶ Z)
    (hef : ModuleCat.ofHom (u.D 0 a) ≫ e.hom = e.hom ≫ f)
    (hdg : ModuleCat.ofHom (u.E p a) ≫ d.hom = d.hom ≫ g)
    (hl : g ≫ l = l ≫ v) :
    f ≫ (e.inv ≫ C.edgeHom h hp hc hv ≫ d.hom) ≫ l =
      ((e.inv ≫ C.edgeHom h hp hc hv ≫ d.hom) ≫ l) ≫ v := by
  unfold edgeHom
  have he :
      ModuleCat.ofHom (u.D 0 a) ≫ ModuleCat.ofHom (C.edge h hp hc hv) =
      ModuleCat.ofHom (C.edge h hp hc hv) ≫ ModuleCat.ofHom (u.E p a) :=
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (Hom.edge C h hp hc hv u h hc hv x).symm)
  rw [← cancel_epi e.hom,← Category.assoc,← hef]
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,he,Category.assoc,← Category.assoc (ModuleCat.ofHom (u.E p a)),
    hdg,Category.assoc,hl]

end Couple
end IsoComm.V23.Page
