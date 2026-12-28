import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Induced maps and fixed classes on a subquotient -/

namespace IsoComm.V23
noncomputable section
variable {A V ι : Type} [CommRing A] [AddCommGroup V] [Module A V]

structure StablePair (s : ι → Module.End A V) where
  upper : Submodule A V
  lower : Submodule A V
  le : lower ≤ upper
  upper_action : ∀ j x, x ∈ upper → s j x ∈ upper
  lower_action : ∀ j x, x ∈ lower → s j x ∈ lower

namespace StablePair
variable {s : ι → Module.End A V} (W : StablePair s)

abbrev sub := W.lower.comap W.upper.subtype
abbrev quotient := ↥W.upper ⧸ W.sub

def restrictS (j : ι) : Module.End A W.upper :=
  (s j).restrict (W.upper_action j)

def action (j : ι) : Module.End A W.quotient :=
  W.sub.mapQ W.sub (W.restrictS j) (by
    intro x hx
    exact W.lower_action j x.val hx)

theorem strict [Nontrivial W.quotient] : W.lower < W.upper := by
  refine lt_of_le_of_ne W.le fun h => ?_
  obtain ⟨z,hz⟩ := exists_ne (0 : W.quotient)
  obtain ⟨x,rfl⟩ := W.sub.mkQ_surjective z
  exact hz ((Submodule.Quotient.mk_eq_zero W.sub).mpr (show x.val ∈ W.lower by
    rw [h]
    exact x.property))

def fixedClass : Prop :=
  ∃ z : W.quotient, z ≠ 0 ∧ ∀ j, W.action j z = z

lemma fixed (h : ∃ x, x ∈ W.upper ∧ x ∉ W.lower ∧ ∀ j, s j x = x) :
    W.fixedClass := by
  obtain ⟨x,hx,hx',hs⟩ := h
  let y : W.upper := ⟨x,hx⟩
  refine ⟨W.sub.mkQ y, fun hz => hx' ((Submodule.Quotient.mk_eq_zero W.sub).mp hz),?_⟩
  intro j
  exact congrArg W.sub.mkQ (show W.restrictS j y = y from Subtype.ext (hs j))

end StablePair
end
end IsoComm.V23
