import Proof.V19CovPuncPoint
import Proof.V19CovPuncFamily
import Proof.V19CxFrameQuot
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The punctual factors and the product functor

The rank is specified on all geometric fibres. Chinese remaindering
identifies the families supported on pairwise distinct constant sections,
of prescribed rank at each section, with the product of the corresponding
punctual families.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame
open scoped Classical TensorProduct

variable {k T B ι : Type} [Field k] [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]
    [Fintype ι] {c : ι → Fin 2 → k} {d : ι → ℕ} {I : Ideal (Plane T)}

def extend (f : T →ₐ[k] B) (I : Ideal (Plane T)) : Ideal (Plane B) :=
  I.map (MvPolynomial.map f.toRingHom)

lemma extend_comp {L : Type} [CommRing L] [Algebra k L] (f : T →ₐ[k] B) (g : B →ₐ[k] L)
    (I : Ideal (Plane T)) : extend g (extend f I) = extend (g.comp f) I := by
  unfold extend
  rw [Ideal.map_map]
  exact congrArg (fun F => I.map F) (RingHom.ext fun x => MvPolynomial.map_map _ _ x)

lemma Family.extend_to (h : Family T I) (f : T →ₐ[k] B) : Family B (extend f I) := by
  let := f.toRingHom.toAlgebra
  obtain ⟨hf,hp⟩ := h
  exact ⟨Module.Finite.equiv (quotientLinear B I),Module.Projective.of_equiv' (quotientLinear B I)⟩

def Rank (k : Type) [Field k] [Algebra k T] (I : Ideal (Plane T)) (r : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (f : T →ₐ[k] L),
    Module.finrank L (Plane L ⧸ extend f I) = r

lemma Rank.extend_to {r : ℕ} (h : Rank k I r) (f : T →ₐ[k] B) :
    Rank k (extend f I) r := by
  intro L _ _ _ g
  rw [extend_comp]
  exact h L _

def profile (c : ι → Fin 2 → k) (d : ι → ℕ) (I : Ideal (Plane T)) : Prop :=
  Family T I ∧ Around I (⨅ i, atPoint T (c i)) ∧
    ∀ i, Rank k (piece I (atPoint T (c i))) (d i)

def block (p : Fin 2 → k) (r : ℕ) (I : Ideal (Plane T)) : Prop :=
  Family T I ∧ Around I (atPoint T p) ∧ Rank k I r

abbrev Fibre (T : Type) [CommRing T] [Algebra k T] (c : ι → Fin 2 → k) (d : ι → ℕ) :=
  {I : Ideal (Plane T) // profile c d I}

abbrev Block (T : Type) [CommRing T] [Algebra k T] (p : Fin 2 → k) (r : ℕ) :=
  {I : Ideal (Plane T) // block p r I}

lemma detach (hc : Injective c) (h : profile c d I) (i : ι) :
    block (c i) (d i) (piece I (atPoint T (c i))) := by
  have hh := piece_around (point_coprime T hc) h.2.1
  refine ⟨(family_iff T (around_coprime (point_coprime T hc) hh)).mp ?_ i,hh i,h.2.2 i⟩
  rw [assemble h.2.1.2]
  exact h.1

lemma attach (hc : Injective c) {w : ι → Ideal (Plane T)}
    (h : ∀ i, block (c i) (d i) (w i)) : profile c d (⨅ i, w i) := by
  have hh (i : ι) := (h i).2.1
  refine ⟨(family_iff T (around_coprime (point_coprime T hc) hh)).mpr (fun i => (h i).1),
    around_iInf hh,fun i => ?_⟩
  rw [piece_iInf (point_coprime T hc) hh]
  exact (h i).2.2

def split (T : Type) [CommRing T] [Algebra k T] (hc : Injective c) (d : ι → ℕ) :
    Fibre T c d ≃ ∀ i, Block T (c i) (d i) where
  toFun I i := ⟨_,detach hc I.property i⟩
  invFun J := ⟨_,attach hc (fun i => (J i).property)⟩
  left_inv I := Subtype.ext (assemble I.property.2.1.2)
  right_inv J := funext fun i => Subtype.ext (piece_iInf (point_coprime T hc)
    (fun i => (J i).property.2.1) i)

end IsoComm.V19.Hilb.Punctual
