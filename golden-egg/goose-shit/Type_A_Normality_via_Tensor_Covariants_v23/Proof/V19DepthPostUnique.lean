import Proof.V19DepthPostPiece

/-! # Uniqueness of extension from degree zero -/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

/-- Vanishing of the ambiguity groups for the successive extensions. -/
def Separated (X Y : DerivedCategory C) (d : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d →
    Subsingleton ((singleFunctor C i).obj ((homologyFunctor C i).obj X) ⟶ Y)

lemma Separated.low {d : ℕ} (h : Separated X Y (d+1)) :
    Separated ((Postnikov.low d).obj X) Y d := by
  intro i hi hd
  have hι := cohom_low d i X (Int.ofNat_le.mpr hd)
  have hh := h i hi (by omega)
  let e := (singleFunctor C i).mapIso (asIso ((homologyFunctor C i).map (inclusion d X)))
  exact (Iso.homCongr e (Iso.refl Y)).subsingleton

lemma restriction_injective (n : ℤ) [X.IsLE (n+1)]
    (h : Subsingleton ((singleFunctor C (n+1)).obj ((homologyFunctor C (n+1)).obj X) ⟶ Y))
    {f g : X ⟶ Y} (he : inclusion n X ≫ f = inclusion n X ≫ g) : f = g := by
  have hz : inclusion n X ≫ (f - g) = 0 := by rw [Preadditive.comp_sub,he,sub_self]
  obtain ⟨u,hu⟩ := Triangle.yoneda_exact₂ _ (distinguished n X) (f - g) hz
  have h0 : u = 0 := by
    rw [← cancel_epi (piece n X).hom]
    exact h.elim _ _
  apply sub_eq_zero.mp
  rw [hu,h0,comp_zero]

theorem faithful (d : ℕ) [X.IsGE 0] [X.IsLE d] [Y.IsGE 0] (h : Separated X Y d) :
    Function.Injective (fun f : X ⟶ Y => (homologyFunctor C 0).map f) := by
  induction d generalizing X with
  | zero => exact (base_bijective 0 X Y).1
  | succ d ih =>
    intro f g he
    have : X.IsLE ((d : ℤ)+1) := by simpa using (inferInstance : X.IsLE (d+1 : ℕ))
    apply restriction_injective d (h (d+1) (by omega) le_rfl)
    apply ih h.low
    change (homologyFunctor C 0).map _ = (homologyFunctor C 0).map _
    change (homologyFunctor C 0).map f = (homologyFunctor C 0).map g at he
    rw [Functor.map_comp,Functor.map_comp,he]

lemma equivariant (d : ℕ) [X.IsGE 0] [X.IsLE d] [Y.IsGE 0] (h : Separated X Y d)
    (f : X ⟶ Y) (u : X ⟶ X) (v : Y ⟶ Y)
    (he : (homologyFunctor C 0).map u ≫ (homologyFunctor C 0).map f =
      (homologyFunctor C 0).map f ≫ (homologyFunctor C 0).map v) :
    u ≫ f = f ≫ v := by
  apply faithful d h
  simpa only [Functor.map_comp] using he

end IsoComm.V19.Postnikov
