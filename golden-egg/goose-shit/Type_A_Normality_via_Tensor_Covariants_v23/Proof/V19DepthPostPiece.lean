import Proof.V19DepthPostPure

/-! # The top layer of a bounded complex and its connecting map -/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

variable (n : ℤ) (X : DerivedCategory C) [X.IsLE (n+1)]

def piece :
    (singleFunctor C (n+1)).obj ((homologyFunctor C (n+1)).obj X) ≅ (high n).obj X := by
  have hi := cohom_high n (n+1) X (by omega)
  exact (singleFunctor C (n+1)).mapIso
      (asIso ((homologyFunctor C (n+1)).map (projection n X))) ≪≫
    (pureIso (n+1) ((high n).obj X)).symm

def corner :
    (singleFunctor C (n+1+1)).obj ((homologyFunctor C (n+1)).obj X) ≅
      ((high n).obj X)⟦(-1 : ℤ)⟧ :=
  (((singleFunctors C).shiftIso (-1) (n+1+1) (n+1) (by omega)).app _).symm ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso (piece n X)

def boundary : ((high n).obj X)⟦(-1 : ℤ)⟧ ⟶ (low n).obj X :=
  ((tower n).obj X).invRotate.mor₁

def connecting :
    (singleFunctor C (n+1+1)).obj ((homologyFunctor C (n+1)).obj X) ⟶ (low n).obj X :=
  (corner n X).hom ≫ boundary n X

variable {X} [Y.IsLE (n+1)]

@[reassoc] lemma piece_natural (f : X ⟶ Y) :
    (singleFunctor C (n+1)).map ((homologyFunctor C (n+1)).map f) ≫ (piece n Y).hom =
      (piece n X).hom ≫ (high n).map f := by
  let H := homologyFunctor C (n+1)
  let s := singleFunctor C (n+1)
  rw [← cancel_mono (pureIso (n+1) ((high n).obj Y)).hom]
  simp only [piece,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,asIso_hom,Category.assoc,
    pureIso_natural,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id,
    ← Functor.map_comp,natural_high]

@[reassoc] lemma corner_natural (f : X ⟶ Y) :
    (singleFunctor C (n+1+1)).map ((homologyFunctor C (n+1)).map f) ≫ (corner n Y).hom =
      (corner n X).hom ≫ ((high n).map f)⟦(-1 : ℤ)⟧' := by
  let e := (singleFunctors C).shiftIso (-1) (n+1+1) (n+1) (by omega)
  have hu := e.inv.naturality ((homologyFunctor C (n+1)).map f)
  change (singleFunctor C (n+1+1)).map _ ≫ _ =
    _ ≫ ((singleFunctor C (n+1)).map _)⟦(-1 : ℤ)⟧' at hu
  simp only [corner,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,Functor.mapIso_hom,Category.assoc]
  rw [← Category.assoc,hu,Category.assoc,← Functor.map_comp,piece_natural,Functor.map_comp]

omit [X.IsLE (n+1)] [Y.IsLE (n+1)] in
@[reassoc] lemma boundary_natural (f : X ⟶ Y) :
    ((high n).map f)⟦(-1 : ℤ)⟧' ≫ boundary n Y = boundary n X ≫ (low n).map f :=
  ((invRotate _).map ((tower n).map f)).comm₁.symm

@[reassoc] lemma connecting_natural (f : X ⟶ Y) :
    (singleFunctor C (n+1+1)).map ((homologyFunctor C (n+1)).map f) ≫ connecting n Y =
      connecting n X ≫ (low n).map f := by
  rw [connecting,connecting,corner_natural_assoc,boundary_natural,Category.assoc]

end IsoComm.V19.Postnikov
