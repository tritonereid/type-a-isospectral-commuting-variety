import Proof.V24PageTransfer

/-! # The first page and its two vanishing ranges -/

noncomputable section
namespace IsoComm.V23.Page.Layer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 110000

open V19 V19.Hilb V19.Hilb.Compare V19.Cx V19.Stratum Layers
open scoped IsoComm.V23.Sheaves
variable {n m r : ℕ} (w : closed n m r)

variable (hr : 0 < r)
  {α : Type} [DecidableEq α] (s : Stratum n m α)

abbrev moduleAt (n m d : ℕ) :=
  tilde (R:=Sheaves.ring n m) (Sheaves.sections n m d)

include hr in
lemma bounds_on (hs : s.rank = r) (hw : p w ∈ s.locus) (d : ℕ) :
    (∀ b : ℤ, b < (r:ℤ)-d → IsZero ((M w b).obj (moduleAt n m d))) ∧
    (Function.Injective s.z → ∀ b : ℤ, b < 2*((r:ℤ)-d) → IsZero ((M w b).obj (moduleAt n m d))) := by
  constructor
  · intro b hb
    exact transfer w hr s hs hw
      (Support.degreeZero (n:=n) (m:=m) (Cx.term n m d)) b ((Ringed.page9 s d).1 b (by rw [hs]; exact hb))
  · intro hz b hb
    exact transfer w hr s hs hw
      (Support.degreeZero (n:=n) (m:=m) (Cx.term n m d)) b ((Ringed.page9 s d).2 hz b (by rw [hs]; exact hb))

include hr in
lemma term_bounds (d : ℕ) :
    (∀ b : ℤ, b < (r:ℤ)-d → IsZero ((M w b).obj (moduleAt n m d))) ∧
    (Distinct w → ∀ b : ℤ, b < 2*((r:ℤ)-d) → IsZero ((M w b).obj (moduleAt n m d))) :=
  bounds_on w hr (PrimeStratum (p w).asIdeal) (rank w hr) rfl d

def first (d : ℕ) (b : ℤ) :
    ((spectral w).page 1).X (d,b) ≅ (M w b).obj (moduleAt n m d) :=
  Supports.firstTerm (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (C n m) d b

include hr in
lemma first_bounds (d : ℕ) :
    (∀ b : ℤ, b < (r:ℤ)-d → IsZero (((spectral w).page 1).X (d,b))) ∧
    (Distinct w → ∀ b : ℤ, b < 2*((r:ℤ)-d) → IsZero (((spectral w).page 1).X (d,b))) :=
  ⟨fun b h => ((term_bounds w hr d).1 _ h).of_iso (first w d b),
   fun hz b h => ((term_bounds w hr d).2 hz _ h).of_iso (first w d b)⟩

end IsoComm.V23.Page.Layer
