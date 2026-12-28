import Proof.V19CxMaps
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.AtPrime

/-!
# Localized cycles, boundaries and cohomology

Degree a+1 is indexed by the preceding differential a. Localization
may be at any submonoid, in particular the complement of any prime.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

namespace Cube

variable {R : Type} [CommRing R] (X : Cube R m) (S : Submonoid R) (a : ℕ)

abbrev Local (a : ℕ) := LocalizedModule S (X.Term a)
abbrev delta (a : ℕ) := LocalizedModule.map S (X.d a)

theorem delta_delta (x : X.Local S a) : X.delta S (a+1) (X.delta S a x) = 0 := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,d_d,LocalizedModule.zero_mk]

abbrev Cycles (a : ℕ) := LinearMap.ker (X.delta S (a+1))

abbrev quotient (a : ℕ) := (LinearMap.range (X.delta S a)).mkQ

/-- The cycles inside the cokernel of the preceding differential. -/
abbrev H (a : ℕ) := (X.Cycles S a).map (X.quotient S a)

def cl (a : ℕ) : X.Cycles S a →ₗ[Localization S] X.H S a :=
  (X.quotient S a).restrict (fun x hx => ⟨x,hx,rfl⟩)

theorem cl_surjective : Function.Surjective (X.cl S a) := by
  intro y
  obtain ⟨x,hx,he⟩ := y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

theorem cl_eq_zero (x : X.Cycles S a) :
    X.cl S a x = 0 ↔ ∃ y, X.delta S a y = x.val := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.mk_eq_zero _

theorem exact_iff :
    Function.Exact (X.delta S a) (X.delta S (a+1)) ↔ Subsingleton (X.H S a) := by
  constructor
  · intro h
    have hz (x : X.H S a) : x = 0 := by
      obtain ⟨z,rfl⟩ := X.cl_surjective S a x
      exact (X.cl_eq_zero S a z).mpr ((h z.val).mp z.property)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h x
    constructor
    · intro hx
      exact (X.cl_eq_zero S a ⟨x,hx⟩).mp (h.elim _ _)
    · rintro ⟨y,rfl⟩
      exact X.delta_delta S a y

namespace Hom

variable {X Y : Cube R m} (f : X.Hom Y)

abbrev loc (S : Submonoid R) (a : ℕ) := LocalizedModule.map S (f.degree a)

lemma loc_comm (x : X.Local S a) :
    Y.delta S a (f.loc S a x) = f.loc S (a+1) (X.delta S a x) := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    simp only [delta,loc,LocalizedModule.map_mk,f.comm]

def cycleMap (S : Submonoid R) (a : ℕ) : X.Cycles S a →ₗ[Localization S] Y.Cycles S a :=
  (f.loc S (a+1)).restrict (by
    intro x hx
    rw [LinearMap.mem_ker,loc_comm,LinearMap.mem_ker.mp hx,map_zero])

@[simp] lemma cycleMap_val (x : X.Cycles S a) :
    (f.cycleMap S a x).val = f.loc S (a+1) x.val := rfl

def onH (S : Submonoid R) (a : ℕ) : X.H S a →ₗ[Localization S] Y.H S a :=
  ((LinearMap.range (X.delta S a)).mapQ (LinearMap.range (Y.delta S a))
    (f.loc S (a+1)) (by
      rintro _ ⟨x,rfl⟩
      exact ⟨f.loc S a x,loc_comm S a f x⟩)).restrict (by
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨f.loc S (a+1) x, (f.cycleMap S a ⟨x,hx⟩).property, rfl⟩)

@[simp] lemma onH_cl (x : X.Cycles S a) :
    f.onH S a (X.cl S a x) = Y.cl S a (f.cycleMap S a x) := rfl

end Hom
end Cube

end IsoComm.V19.Cx
