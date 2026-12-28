import Proof.V19DepthPostCompare

/-! # A two-sided extension criterion for derived isomorphisms -/

noncomputable section
namespace IsoComm.V23
open CategoryTheory DerivedCategory V19.Postnikov
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]

/-- Vanishing of the uniqueness and existence groups above degree zero. -/
def ExtConditions (X Y : DerivedCategory C) : Prop :=
  ∀ i : ℕ, 0 < i → ∀ a : ℤ, a < (i : ℤ) + 2 →
    Subsingleton ((singleFunctor C a).obj ((homologyFunctor C i).obj X) ⟶ Y)

variable {X Y : DerivedCategory C}

lemma ExtConditions.separated (h : ExtConditions X Y) (d : ℕ) : Separated X Y d :=
  fun i hi _ => h i hi i (by omega)

def noAction (X : DerivedCategory C) : Empty → (X ⟶ X) := Empty.elim

lemma ExtConditions.clear (h : ExtConditions X Y) (d : ℕ) :
    Unobstructed (noAction X) (noAction Y) d :=
  fun i hi _ z _ => (h i hi _ (by omega)).elim z 0

theorem compare (a b : ℕ) [X.IsGE 0] [X.IsLE a] [Y.IsGE 0] [Y.IsLE b]
    (hXX : ExtConditions X X) (hXY : ExtConditions X Y)
    (hYX : ExtConditions Y X) (hYY : ExtConditions Y Y)
    (e : (homologyFunctor C 0).obj X ≅ (homologyFunctor C 0).obj Y) :
    ∃ E : X ≅ Y, (homologyFunctor C 0).map E.hom = e.hom := by
  obtain ⟨E,hE,_⟩ := V19.Postnikov.compare a b (hXX.separated _) (hXY.separated _)
    (hYX.separated _) (hYY.separated _) (hXY.clear _) (hYX.clear _) e (fun j => j.elim)
  exact ⟨E,hE⟩

end IsoComm.V23
