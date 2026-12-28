import Proof.V19DepthFamGood
import Proof.V19DepthGeometry32

/-! # Complex affine test schemes and their maps -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false

lemma has (a : ↥S) : S.Nonempty := ⟨_,a.property⟩

abbrev aff (T : Type) [CommRing T] := Spec (.of T)

abbrev scal (T : Type) [CommRing T] [Algebra ℂ T] : aff T ⟶ aff ℂ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ T))

abbrev contramap (g : T →ₐ[ℂ] B) : aff B ⟶ aff T :=
  Spec.map (CommRingCat.ofHom g.toRingHom)

lemma contra_inj : Function.Injective (contramap (T := T) (B := B)) := by
  intro f g h
  have e : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective h
  exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x

lemma contra_comp (f : T →ₐ[ℂ] B) (g : B →ₐ[ℂ] D) :
    contramap (g.comp f) = contramap g ≫ contramap f :=
  Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)

lemma contra_id (T : Type) [CommRing T] [Algebra ℂ T] :
    contramap (AlgHom.id ℂ T) = 𝟙 _ :=
  Spec.map_id _

@[reassoc] lemma contra_scal (g : T →ₐ[ℂ] B) : contramap g ≫ scal T = scal B := by
  rw [contramap,scal,scal,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun c => g.commutes c)))

lemma contra_surj (f : aff B ⟶ aff T) (h : f ≫ scal T = scal B) :
    ∃ g : T →ₐ[ℂ] B, contramap g = f := by
  obtain ⟨g,rfl⟩ := Spec.map_surjective f
  rw [scal,scal,← Spec.map_comp] at h
  have e := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  exact ⟨{ toRingHom := g.hom, commutes' := fun c => DFunLike.congr_fun e c },rfl⟩

abbrev Points (n m : ℕ) (T : Type) [CommRing T] [Algebra ℂ T] :=
  {f : aff T ⟶ Glued.base n m // f ≫ Glued.structureMap n m = scal T}

def pull (f : Points n m T) (g : T →ₐ[ℂ] B) : Points n m B :=
  ⟨contramap g ≫ f.val,by rw [Category.assoc,f.property,contra_scal]⟩

lemma pull_comp (f : Points n m T) (g : T →ₐ[ℂ] B) (h : B →ₐ[ℂ] D) :
    pull (pull f g) h = pull f (h.comp g) := by
  apply Subtype.ext
  change contramap h ≫ contramap g ≫ f.val = contramap (h.comp g) ≫ f.val
  rw [contra_comp,Category.assoc]

lemma pull_id (f : Points n m T) : pull f (AlgHom.id ℂ T) = f := by
  apply Subtype.ext
  change contramap _ ≫ f.val = f.val
  rw [contra_id,Category.id_comp]

def chart (a : ↥S) (f : A S →ₐ[ℂ] T) : Points n m T :=
  ⟨contramap f ≫ Glued.baseMap S (has a), by
    erw [Category.assoc,Glued.baseMap_structureMap]
    exact contra_scal f⟩

lemma chart_inj (a : ↥S) : Function.Injective (chart (T := T) a) := by
  intro f g h
  apply contra_inj
  have := Glued.base_open S (has a)
  apply (cancel_mono (Glued.baseMap S (has a))).mp
  exact congrArg Subtype.val h

lemma chart_pull (a : ↥S) (f : A S →ₐ[ℂ] T) (g : T →ₐ[ℂ] B) :
    pull (chart a f) g = chart a (g.comp f) := by
  apply Subtype.ext
  change contramap g ≫ contramap f ≫ _ = contramap (g.comp f) ≫ _
  rw [contra_comp,Category.assoc]

lemma chart_sub (a : ↥S) (b : ↥W) (h : S ⊆ W) (f : A W →ₐ[ℂ] T) :
    chart a (f.comp (restrictCoeffs h)) = chart b f := by
  apply Subtype.ext
  change contramap (f.comp (restrictCoeffs h)) ≫ Glued.baseMap S _ =
    contramap f ≫ Glued.baseMap W _
  rw [contra_comp,Category.assoc]
  exact congrArg (contramap f ≫ ·)
    (Glued.baseMap_comp h ⟨_,a.property⟩ ⟨_,b.property⟩)

end Global
end IsoComm.V19.Hilb.Frame

