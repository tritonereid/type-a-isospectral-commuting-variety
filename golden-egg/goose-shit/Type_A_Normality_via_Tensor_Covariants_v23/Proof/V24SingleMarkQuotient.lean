import Proof.V24SingleMarkExact

/-! # The kernel of the restriction between two quotients -/

noncomputable section
namespace IsoComm.V23.SingleMark
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Type} [CommRing B] {X Y Z : ModuleCat.{0} B}
  {f : X ⟶ Y} {g : Y ⟶ Z}

structure QuotientRow (f : X ⟶ Y) (g : Y ⟶ Z) (I J K : Ideal B) where
  bot : J = ⊥
  same : K = I
  first : I ≃ₗ[B] X
  second : (B ⧸ J) ≃ₗ[B] Y
  third : (B ⧸ K) ≃ₗ[B] Z
  lift : ∀ x : I, f (first x) = second (Ideal.Quotient.mk J x.val)
  restrict : ∀ x : B, g (second (Ideal.Quotient.mk J x)) = third (Ideal.Quotient.mk K x)

namespace QuotientRow

variable {I J K : Ideal B} (s : QuotientRow f g I J K)

include s

theorem zero : f ≫ g = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := s.first.surjective x
  change g (f (s.first x)) = 0
  rw [s.lift,s.restrict,(Ideal.Quotient.eq_zero_iff_mem).mpr
    (show x.val ∈ K from s.same.symm ▸ x.property),map_zero]

theorem shortExact (z : f ≫ g = 0) : (ShortComplex.mk f g z).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective f).mpr ?_)
    ((ModuleCat.epi_iff_surjective g).mpr ?_)
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro y
    change g y = 0 ↔ y ∈ Set.range f
    obtain ⟨y,rfl⟩ := s.second.surjective y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    have hk : b ∈ K ↔ b ∈ I := by rw [s.same]
    rw [s.restrict,map_eq_zero_iff _ s.third.injective,Ideal.Quotient.eq_zero_iff_mem,hk]
    constructor
    · intro h
      exact ⟨s.first ⟨b,h⟩,s.lift _⟩
    · rintro ⟨x,hx⟩
      have hz : g (f x) = 0 := congrArg (fun l : X ⟶ Z => l x) z
      rw [hx,s.restrict,map_eq_zero_iff _ s.third.injective,
        Ideal.Quotient.eq_zero_iff_mem,hk] at hz
      exact hz
  · intro x y h
    obtain ⟨x,rfl⟩ := s.first.surjective x
    obtain ⟨y,rfl⟩ := s.first.surjective y
    rw [s.lift,s.lift,s.second.injective.eq_iff,Ideal.Quotient.eq,s.bot,Submodule.mem_bot,
      sub_eq_zero] at h
    exact congrArg s.first (Subtype.ext h)
  · intro y
    obtain ⟨y,rfl⟩ := s.third.surjective y
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨_,s.restrict b⟩

end QuotientRow

end IsoComm.V23.SingleMark
