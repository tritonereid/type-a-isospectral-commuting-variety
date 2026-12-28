import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Depth.Basic

/-!
# Essential injective extensions of modules

We construct an injective hull inside an arbitrary injective extension.
The elementwise form of essentiality is convenient for support tests
with no finite generation assumption on the source.
-/

noncomputable section
namespace IsoComm.V19.Hull
open CategoryTheory

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Essential (A B : Submodule R M) : Prop :=
  A ≤ B ∧ ∀ x ∈ B, x ≠ 0 → ∃ a : R, a • x ∈ A ∧ a • x ≠ 0

lemma essential_max (A : Submodule R M) : ∃ E, Maximal (Essential A) E := by
  have h : Essential A A := ⟨le_rfl,fun x hx h => ⟨1,by simpa,by simpa⟩⟩
  suffices ∃ E, A ≤ E ∧ Maximal (fun E => E ∈ {E | Essential A E}) E from
    this.imp fun _ he => he.2
  refine zorn_le_nonempty₀ _ (fun c hc chain y hy => ?_) _ h
  refine ⟨sSup c,⟨(hc hy).1.trans (le_sSup hy),fun x hx hne => ?_⟩,fun _ hz => le_sSup hz⟩
  obtain ⟨B,hB,hx⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp hx
  exact (hc hB).2 x hx hne

lemma disjoint_max (E : Submodule R M) : ∃ L, Maximal (Disjoint E) L := by
  suffices ∃ L : Submodule R M, ⊥ ≤ L ∧ Maximal (fun L => L ∈ {L | Disjoint E L}) L from
    this.imp fun _ hl => hl.2
  refine zorn_le_nonempty₀ _ (fun c hc chain y hy => ?_) _ disjoint_bot_right
  refine ⟨sSup c,Submodule.disjoint_def.mpr (fun x hx h => ?_),fun _ hz => le_sSup hz⟩
  obtain ⟨B,hB,hx'⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ chain.directedOn).mp h
  exact Submodule.disjoint_def.mp (hc hB) x hx hx'

lemma dense {E L : Submodule R M} (h : Maximal (Disjoint E) L) {x : M} (hx : x ∉ L) :
    ∃ y ∈ E, y ≠ 0 ∧ ∃ a : R, y - a • x ∈ L := by
  have h' : ¬ Disjoint E (L ⊔ Submodule.span R {x}) := fun hd =>
    hx (h.2 hd le_sup_left ((le_sup_right : Submodule.span R {x} ≤ _)
      (Submodule.subset_span (Set.mem_singleton x))))
  rw [Submodule.disjoint_def] at h'
  push Not at h'
  obtain ⟨y,hy,hmem,hn⟩ := h'
  obtain ⟨l,hl,t,ht,rfl⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨_,hy,hn,a,by simpa⟩

theorem injective_of_max {A E : Submodule R M} (he : Maximal (Essential A) E)
    (h : Module.Injective R M) : Module.Injective R E := by
  obtain ⟨L,hL⟩ := disjoint_max E
  have hi : Function.Injective (L.mkQ.comp E.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hL.1 x x.property
      ((Submodule.Quotient.mk_eq_zero L).mp hx))
  obtain ⟨g,hg⟩ := h.out (L.mkQ.comp E.subtype) hi E.subtype
  let p := g.comp L.mkQ
  have hp (x : M) (hx : x ∈ E) : p x = x := hg ⟨x,hx⟩
  have hz (x : M) (hx : x ∈ L) : p x = 0 := by
    have hq : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hx
    simp [p,hq]
  have hle : E ≤ LinearMap.range p := fun x hx => ⟨x,hp _ hx⟩
  have he' : LinearMap.range p ≤ E := by
    refine he.2 ⟨he.1.1.trans hle,?_⟩ hle
    rintro _ ⟨x,rfl⟩ hn
    obtain ⟨y,hy,hn',a,ha⟩ := dense hL (fun hx => hn (hz x hx))
    have eq := hz _ ha
    rw [map_sub,map_smul,hp y hy,sub_eq_zero] at eq
    obtain ⟨b,hb,hne⟩ := he.1.2 y hy hn'
    exact ⟨b*a,by rwa [mul_smul,← eq],by rwa [mul_smul,← eq]⟩
  constructor
  intro X Y _ _ _ _ i hi f
  obtain ⟨q,hq⟩ := h.out i hi (E.subtype.comp f)
  refine ⟨(p.comp q).codRestrict E (fun y => he' ⟨q y,rfl⟩),fun x => ?_⟩
  apply Subtype.ext
  change p (q (i x)) = _
  rw [hq]
  exact hp _ (f x).property

theorem exists_hull (A : ModuleCat.{0} R) :
    ∃ I : ModuleCat.{0} R, Injective I ∧ ∃ f : A ⟶ I, Mono f ∧
      ∀ x : I, x ≠ 0 → ∃ (a : R) (y : A), f y = a • x ∧ y ≠ 0 := by
  let M := Injective.under A
  let i : A →ₗ[R] M := (Injective.ι A).hom
  have hi : Function.Injective i := (ModuleCat.mono_iff_injective _).mp inferInstance
  obtain ⟨E,hE⟩ := essential_max (LinearMap.range i)
  have h : Module.Injective R M := (Module.injective_iff_injective_object R M).mpr
    (show Injective M from inferInstance)
  let f := i.codRestrict E (fun x => hE.1.1 ⟨x,rfl⟩)
  refine ⟨ModuleCat.of R E,(Module.injective_iff_injective_object R E).mp
    (injective_of_max hE h),ModuleCat.ofHom f,
    (ModuleCat.mono_iff_injective _).mpr (fun x y he => hi (congrArg Subtype.val he)),?_⟩
  intro x hx
  change x ≠ (0 : E) at hx
  obtain ⟨a,⟨y,hy⟩,hny⟩ := hE.1.2 x.val x.property (fun h => hx (Subtype.ext h))
  refine ⟨a,y,Subtype.ext hy,fun h => hny ?_⟩
  rw [← hy,h,map_zero]

end IsoComm.V19.Hull

