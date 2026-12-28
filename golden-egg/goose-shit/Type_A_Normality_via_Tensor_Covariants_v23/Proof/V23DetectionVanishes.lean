import Proof.V23DetectionResolution
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.Algebra.Homology.HomologicalComplex

/-! # Exactness of the complex of morphisms into an injective complex -/
noncomputable section
namespace IsoComm.V23.Detection
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 480000

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
    (I : CochainComplex C ℤ)

def Vanishes (X : C) : Prop :=
  ∀ (q : ℤ) (f : X ⟶ I.X q), f ≫ I.d q (q+1) = 0 →
    ∃ g : X ⟶ I.X (q-1), g ≫ I.d (q-1) q = f

variable {I}

theorem Vanishes.retract {X Y : C} (hY : Vanishes I Y) (e : Retract X Y) :
    Vanishes I X := by
  intro q f hf
  obtain ⟨g,hg⟩ := hY q (e.r ≫ f) (by rw [Category.assoc,hf,comp_zero])
  refine ⟨e.i ≫ g,?_⟩
  rw [Category.assoc,hg,← Category.assoc,e.retract,Category.id_comp]

theorem Vanishes.sum {X T : C} {κ : Type} [Fintype κ]
    (a : κ → (X ⟶ T)) (b : κ → (T ⟶ X))
    (h : ∑ i, a i ≫ b i = 𝟙 X) (hT : Vanishes I T) : Vanishes I X := by
  intro q f hf
  choose g hg using fun i => hT q (b i ≫ f) (by rw [Category.assoc,hf,comp_zero])
  refine ⟨∑ i, a i ≫ g i,?_⟩
  simp only [Preadditive.sum_comp,Category.assoc,hg]
  calc
    _ = (∑ i, a i ≫ b i) ≫ f := by simp only [Preadditive.sum_comp,Category.assoc]
    _ = f := by rw [h,Category.id_comp]

theorem Vanishes.step [∀ q, Injective (I.X q)] (S : ShortComplex C)
    (hS : S.ShortExact) (ha : Vanishes I S.X₁) (hb : Vanishes I S.X₂) :
    Vanishes I S.X₃ := by
  have := hS.mono_f
  have := hS.epi_g
  intro q f hf
  obtain ⟨g,hg⟩ := hb q (S.g ≫ f) (by rw [Category.assoc,hf,comp_zero])
  have hfg : (S.f ≫ g) ≫ I.d (q-1) (q-1+1) = 0 := by
    rw [sub_add_cancel,Category.assoc,hg,← Category.assoc,S.zero,zero_comp]
  obtain ⟨b,hb⟩ := ha (q-1) (S.f ≫ g) hfg
  let c := Injective.factorThru b S.f
  have hc : S.f ≫ c = b := Injective.comp_factorThru b S.f
  let t := g - c ≫ I.d (q-1-1) (q-1)
  have ht : S.f ≫ t = 0 := by
    dsimp only [t]
    rw [Preadditive.comp_sub,← Category.assoc,hc,hb,sub_self]
  refine ⟨hS.exact.desc t ht,?_⟩
  apply (cancel_epi S.g).mp
  rw [← Category.assoc,hS.exact.g_desc]
  dsimp only [t]
  rw [Preadditive.sub_comp,Category.assoc,I.d_comp_d,comp_zero,sub_zero,hg]

theorem Vanishes.resolution [∀ j, Injective (I.X j)]
    (W : ℕ → C) (d : ∀ q : ℕ, W (q+1) ⟶ W q)
    (hd : ∀ q, d (q+1) ≫ d q = 0)
    (he : ∀ q, (ShortComplex.mk (d (q+1)) (d q) (hd q)).Exact)
    (hp : ∀ q, Vanishes I (W q)) (n : ℕ) (hn : IsZero (W (n+1))) :
    Vanishes I (cokernel (d 0)) :=
  of_finite_resolution (Vanishes I) Vanishes.step W d hd he hp n hn

end IsoComm.V23.Detection

