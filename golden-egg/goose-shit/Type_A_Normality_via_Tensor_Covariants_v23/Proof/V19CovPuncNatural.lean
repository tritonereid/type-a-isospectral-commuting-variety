import Proof.V19CovPuncProduct

/-!
# Naturality of the punctual decomposition
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame
open scoped Classical
variable {k T B ι : Type} [Field k] [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]
    [Fintype ι] {c : ι → Fin 2 → k} {d : ι → ℕ} {I : Ideal (Plane T)}
    (f : T →ₐ[k] B)

lemma Around.extend_to {p : Fin 2 → k} (h : Around I (atPoint T p)) :
    Around (extend f I) (atPoint B p) := by
  rw [← map_point f]
  exact h.map _

lemma extend_piece (hc : Injective c) (h : Around I (⨅ i, atPoint T (c i))) (i : ι) :
    extend f (piece I (atPoint T (c i))) = piece (extend f I) (atPoint B (c i)) := by
  rw [extend,map_piece (point_coprime T hc) _ h,map_point]
  rfl

lemma extend_inter {w : ι → Ideal (Plane T)} (hw : Pairwise (IsCoprime on w)) :
    extend f (⨅ i, w i) = ⨅ i, extend f (w i) := map_inter hw _

lemma extend_profile (hc : Injective c) (h : profile c d I) : profile c d (extend f I) := by
  refine ⟨h.1.extend_to f,?_,fun i => ?_⟩
  · have hm := h.2.1.map (MvPolynomial.map f.toRingHom)
    simpa only [extend,map_inter (point_coprime T hc),map_point] using hm
  · rw [← extend_piece f hc h.2.1]
    exact (h.2.2 i).extend_to f

def onFibre (hc : Injective c) (I : Fibre T c d) : Fibre B c d :=
  ⟨_,extend_profile f hc I.property⟩

def onBlock {p : Fin 2 → k} {r : ℕ} (I : Block T p r) : Block B p r :=
  ⟨_,I.property.1.extend_to f,Around.extend_to f I.property.2.1,I.property.2.2.extend_to f⟩

lemma split_natural (hc : Injective c) (I : Fibre T c d) :
    split B hc d (onFibre f hc I) = fun i => onBlock f (split T hc d I i) :=
  funext fun i => Subtype.ext (extend_piece f hc I.property.2.1 i).symm

end IsoComm.V19.Hilb.Punctual
