import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# A Hom comparison for complexes

If a map U → H(S) represents maps from each term of S by maps from
the corresponding term of U, it lifts all chain maps and reflects
homotopies. When S maps to a K-injective complex and U is K-projective,
the resulting map on derived morphisms is bijective.
-/

noncomputable section
namespace IsoComm.V23.McKay.Chain
open CategoryTheory CategoryTheory.Limits DerivedCategory HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 450000

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
  (H : C ⥤ D) [H.Additive]
  {S K : CochainComplex C ℤ} {U : CochainComplex D ℤ}
  (u : U ⟶ (H.mapHomologicalComplex (.up ℤ)).obj S)

def Represents : Prop :=
  ∀ (i : ℤ) (Y : C), Function.Bijective (fun f : S.X i ⟶ Y => u.f i ≫ H.map f)

abbrev mapped (f : S ⟶ K) : U ⟶ (H.mapHomologicalComplex (.up ℤ)).obj K :=
  u ≫ (H.mapHomologicalComplex (.up ℤ)).map f

lemma surjective (hu : Represents H u) (K : CochainComplex C ℤ) :
    Function.Surjective (mapped H u (K:=K)) := by
  intro f
  choose g hg using fun i => (hu i (K.X i)).2 (f.f i)
  dsimp only at hg
  have comm (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel i j) :
      g i ≫ K.d i j = S.d i j ≫ g j := by
    apply (hu i (K.X j)).1
    change u.f i ≫ H.map _ = u.f i ≫ H.map _
    rw [H.map_comp,H.map_comp,← Category.assoc,hg,← Category.assoc]
    have h : u.f i ≫ H.map (S.d i j) = U.d i j ≫ u.f j := u.comm i j
    rw [h,Category.assoc,hg]
    exact f.comm i j
  refine ⟨⟨g,comm⟩,?_⟩
  ext i
  exact hg i

def liftHomotopy (hu : Represents H u) {f g : S ⟶ K}
    (h : Homotopy (mapped H u f) (mapped H u g)) : Homotopy f g := by
  let k (i j : ℤ) := ((hu i (K.X j)).2 (h.hom i j)).choose
  have hk (i j : ℤ) : u.f i ≫ H.map (k i j) = h.hom i j :=
    ((hu i (K.X j)).2 (h.hom i j)).choose_spec
  refine ⟨k,fun i j hij => (hu i (K.X j)).1 ?_,fun i => (hu i (K.X i)).1 ?_⟩
  · change u.f i ≫ H.map (k i j) = u.f i ≫ H.map 0
    rw [hk,h.zero _ _ hij,H.map_zero,comp_zero]
  · let a := (ComplexShape.up ℤ).next i
    let b := (ComplexShape.up ℤ).prev i
    change u.f i ≫ H.map (f.f i) = u.f i ≫ H.map
      (S.d i a ≫ k a i + k i b ≫ K.d b i + g.f i)
    have hd : u.f i ≫ H.map (S.d i a) = U.d i a ≫ u.f a := u.comm i a
    have h₁ : u.f i ≫ H.map (S.d i a ≫ k a i) = U.d i a ≫ h.hom a i := by
      rw [H.map_comp,← Category.assoc,hd,Category.assoc,hk]
    have h₂ : u.f i ≫ H.map (k i b ≫ K.d b i) = h.hom i b ≫ H.map (K.d b i) := by
      rw [H.map_comp,← Category.assoc,hk]
    rw [H.map_add,H.map_add,Preadditive.comp_add,Preadditive.comp_add,h₁,h₂]
    exact h.comm i

variable (S K) in
def Computes : Prop :=
  Function.Bijective (Qh.map :
    ((HomotopyCategory.quotient _ _).obj S ⟶ (HomotopyCategory.quotient _ _).obj K) → _)

lemma represents_map (h : Computes S K) :
    Function.Surjective (Q.map : (S ⟶ K) → _) := by
  intro f
  obtain ⟨g,hg⟩ := h.2 ((quotientCompQhIso C).hom.app _ ≫ f ≫ (quotientCompQhIso C).inv.app _)
  obtain ⟨k,rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨k,?_⟩
  rw [← cancel_epi ((quotientCompQhIso C).hom.app S),← quotientCompQhIso_hom_naturality,hg]
  simp

lemma map_eq_iff (h : Computes S K) (f g : S ⟶ K) :
    Q.map f = Q.map g ↔ Nonempty (Homotopy f g) := by
  rw [← cancel_epi ((quotientCompQhIso C).hom.app S),← quotientCompQhIso_hom_naturality,
    ← quotientCompQhIso_hom_naturality,cancel_mono,h.1.eq_iff]
  exact ⟨fun e => ⟨HomotopyCategory.homotopyOfEq _ _ e⟩,
    fun ⟨k⟩ => HomotopyCategory.eq_of_homotopy _ _ k⟩

theorem derived_bijective (hu : Represents H u) [K.IsKInjective] [U.IsKProjective]
    (b : (Q.obj S ⟶ Q.obj K) → (Q.obj U ⟶ Q.obj ((H.mapHomologicalComplex _).obj K)))
    (hb : ∀ f : S ⟶ K, b (Q.map f) = Q.map (mapped H u f)) :
    Function.Bijective b := by
  have hs : Computes S K := CochainComplex.IsKInjective.Qh_map_bijective _ _
  have ht : Computes U ((H.mapHomologicalComplex _).obj K) :=
    CochainComplex.IsKProjective.Qh_map_bijective _ _
  constructor
  · intro f g e
    obtain ⟨f,rfl⟩ := represents_map hs f
    obtain ⟨g,rfl⟩ := represents_map hs g
    rw [hb,hb,map_eq_iff ht] at e
    exact (map_eq_iff hs f g).mpr ⟨liftHomotopy H u hu e.some⟩
  · intro g
    obtain ⟨f,rfl⟩ := represents_map ht g
    obtain ⟨k,rfl⟩ := surjective H u hu K f
    exact ⟨Q.map k,hb k⟩

end IsoComm.V23.McKay.Chain
