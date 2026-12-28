import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A split-injectivity test over an affine algebra -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

lemma closed_point (k : Type*) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A]
    (p : Ideal A) [p.IsMaximal] : ∃ f : A →ₐ[k] k, RingHom.ker f.toRingHom = p := by
  let := Ideal.Quotient.field p
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
  let g : (A ⧸ p) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ k p),?_⟩
  ext a
  change g.toRingHom (Ideal.Quotient.mk p a) = 0 ↔ a ∈ p
  rw [map_eq_zero_iff _ g.injective,Ideal.Quotient.eq_zero_iff_mem]

variable {N M T : Type*} [AddCommGroup N] [AddCommGroup M] [AddCommGroup T]
    [Module A N] [Module A M] [Module A T]

lemma nak [IsNoetherianRing A] [Module.Finite A N] (K : Submodule A N)
    (h : ∀ p : Ideal A, p.IsMaximal → K ≤ p • K) : K = ⊥ := by
  by_contra hne
  have hn : K.annihilator ≠ ⊤ := fun ht => hne (Submodule.annihilator_eq_top_iff.mp ht)
  obtain ⟨p,hp,hp'⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul p K
    (IsNoetherian.noetherian K) (h p hp)
  have hrp := hp' (show r ∈ K.annihilator from Submodule.mem_annihilator.mpr hr')
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.sub_mem hrp hr))

lemma split [IsNoetherianRing A] [Module.Finite A N]
    [Module.Projective A M] [Module.Projective A T]
    (f : N →ₗ[A] M) (g : M →ₗ[A] T) (hs : Function.Surjective g)
    (he : Function.Exact f g) (h : ∀ p : Ideal A, p.IsMaximal →
      ∀ y : N, f y = 0 → y ∈ p • (⊤ : Submodule A N)) :
    ∃ t : M →ₗ[A] N, t.comp f = .id := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property g LinearMap.id hs
  have hs' (y : T) : g (s y) = y := LinearMap.congr_fun hs y
  let u := LinearMap.id - s.comp g
  have hu (x : M) : u x ∈ LinearMap.range f :=
    (he _).mp (by change g (x - s (g x)) = 0; rw [map_sub,hs',sub_self])
  obtain ⟨t,ht⟩ := Module.projective_lifting_property f.rangeRestrict
    (u.codRestrict _ hu) f.surjective_rangeRestrict
  have ht' (x : M) : f (t x) = x - s (g x) := congrArg Subtype.val (LinearMap.congr_fun ht x)
  let v := LinearMap.id - t.comp f
  have hv : LinearMap.range v ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    change f (x-t (f x)) = 0
    rw [map_sub,ht',(he (f x)).mpr ⟨x,rfl⟩,map_zero,sub_zero,sub_self]
  have hk : LinearMap.ker f = ⊥ := by
    apply nak
    intro p hp y hy
    have hyy : v y = y := by
      change y - t (f y) = y
      rw [LinearMap.mem_ker.mp hy,map_zero,sub_zero]
    have hm : y ∈ (p • (⊤ : Submodule A N)).map v :=
      ⟨y,h p hp y (LinearMap.mem_ker.mp hy),hyy⟩
    rw [Submodule.map_smul'',Submodule.map_top] at hm
    exact (Submodule.smul_mono (le_refl p) hv) hm
  refine ⟨t,LinearMap.ext fun x => (LinearMap.ker_eq_bot.mp hk) ?_⟩
  change f (t (f x)) = f x
  rw [ht',(he (f x)).mpr ⟨x,rfl⟩,map_zero,sub_zero]

end IsoComm.V19.Hilb.Smooth
