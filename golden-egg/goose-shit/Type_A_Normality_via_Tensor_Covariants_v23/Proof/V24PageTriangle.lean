import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Proof.V24PageShort

/-! # The functorial filtration triangles in the bounded below derived category -/

noncomputable section
namespace IsoComm.V23.Page.Cut
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℤ)

abbrev D (p : ℤ) : DerivedCategory.Plus A :=
  DerivedCategory.Plus.Q.obj ⟨piece K p,p,inferInstance⟩

abbrev E (p : ℤ) : DerivedCategory.Plus A :=
  (DerivedCategory.Plus.singleFunctor A p).obj (K.X p)

variable {p q t : ℤ}

def I (hpq : p ≤ q) : D K q ⟶ D K p := ObjectProperty.homMk (Q.map (inclusion K hpq))

lemma I_id (p : ℤ) : I K (p:=p) le_rfl = 𝟙 _ := by
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map (inclusion K _) = 𝟙 _
  rw [to_self,CategoryTheory.Functor.map_id]

lemma I_comp (hpq : p ≤ q) (hqt : q ≤ t) :
    I K hqt ≫ I K hpq = I K (hpq.trans hqt) := by
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map (inclusion K hqt) ≫ Q.map (inclusion K hpq) = Q.map _
  rw [← Functor.map_comp,to_comp]

lemma I_iso [K.IsStrictlyGE 0] (hpq : p ≤ q) (hq : q ≤ 0) : IsIso (I K hpq) := by
  have := iso_full K hpq hq
  have : IsIso (DerivedCategory.Plus.ι.map (I K hpq)) := by
    change IsIso (Q.map (inclusion K hpq))
    infer_instance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

lemma D_zero {m : ℤ} [K.IsStrictlyLE m] (hm : m < p) : IsZero (D K p) := by
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  rw [CategoryTheory.Functor.map_id,Functor.map_zero]
  exact (Q.map_isZero (piece_empty K hm)).eq_of_src _ _

def J (p : ℤ) : D K p ⟶ E K p := ObjectProperty.homMk (Q.map (project K p))

def δ (p : ℤ) : E K p ⟶ (D K (p+1))⟦(1:ℤ)⟧ :=
  DerivedCategory.Plus.ι.preimage (triangleOfSESδ (shortExact K p) ≫
    (DerivedCategory.Plus.ι.commShiftIso (1:ℤ)).inv.app (D K (p+1)))

def triangle (p : ℤ) : Triangle (DerivedCategory.Plus A) :=
  Triangle.mk (I K (by omega)) (J K p) (δ K p)

lemma δ_map (p : ℤ) : DerivedCategory.Plus.ι.map (δ K p) ≫
    (DerivedCategory.Plus.ι.commShiftIso (1:ℤ)).hom.app (D K (p+1)) =
      triangleOfSESδ (shortExact K p) := by
  rw [δ,Functor.map_preimage,Category.assoc,Iso.inv_hom_id_app]
  exact Category.comp_id (triangleOfSESδ (shortExact K p))

lemma distinguished (p : ℤ) : triangle K p ∈ distTriang _ := by
  rw [← DerivedCategory.Plus.ι.map_distinguished_iff]
  change Triangle.mk (Q.map (step K p)) (Q.map (project K p))
    (DerivedCategory.Plus.ι.map (δ K p) ≫
      (DerivedCategory.Plus.ι.commShiftIso (1:ℤ)).hom.app (D K (p+1))) ∈ distTriang _
  rw [δ_map]
  exact triangleOfSES_distinguished (shortExact K p)

variable {K} {L : CochainComplex A ℤ} (f : K ⟶ L)

def mapD (p : ℤ) : D K p ⟶ D L p := ObjectProperty.homMk (Q.map (map f p))

abbrev mapE (p : ℤ) : E K p ⟶ E L p :=
  (DerivedCategory.Plus.singleFunctor A p).map (f.f p)

lemma I_nat (hpq : p ≤ q) : mapD f q ≫ I L hpq = I K hpq ≫ mapD f p := by
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map (map f q) ≫ Q.map (inclusion L hpq) = Q.map (inclusion K hpq) ≫ Q.map (map f p)
  rw [← Functor.map_comp,← Functor.map_comp,to_nat]

lemma J_nat (p : ℤ) : mapD f p ≫ J L p = J K p ≫ mapE f p := by
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map (map f p) ≫ Q.map (project L p) = Q.map (project K p) ≫ Q.map (termMap p f)
  rw [← Functor.map_comp,← Functor.map_comp,project_nat]

def triangleMap (p : ℤ) : triangle K p ⟶ triangle L p where
  hom₁ := mapD f (p+1)
  hom₂ := mapD f p
  hom₃ := mapE f p
  comm₁ := (I_nat f (p:=p) (q:=p+1) (by omega)).symm
  comm₂ := (J_nat f p).symm
  comm₃ := by
    apply DerivedCategory.Plus.ι.map_injective
    change DerivedCategory.Plus.ι.map (δ K p ≫ (mapD f (p+1))⟦(1:ℤ)⟧') =
      DerivedCategory.Plus.ι.map (mapE f p ≫ δ L p)
    rw [Functor.map_comp,Functor.map_comp,← cancel_mono
      ((DerivedCategory.Plus.ι.commShiftIso (1:ℤ)).hom.app (D L (p+1))),
      Category.assoc,Category.assoc,δ_map]
    rw [Functor.commShiftIso_hom_naturality,← Category.assoc,δ_map]
    exact triangleOfSESδ_naturality (shortExact K p) (shortExact L p) (sequenceMap p f)

end IsoComm.V23.Page.Cut
