import Proof.V19DepthPostUnique

/-! # Equivariant lifting through the canonical truncations -/

noncomputable section
namespace IsoComm.V19.Postnikov
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable {X Y : DerivedCategory C}

variable {ι : Type w} (u : ι → (X ⟶ X)) (v : ι → (Y ⟶ Y))

/-- Only equivariant obstructions need to vanish. -/
def Unobstructed (d : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d →
    ∀ z : (singleFunctor C ((i : ℤ)+1)).obj ((homologyFunctor C i).obj X) ⟶ Y,
      (∀ j, (singleFunctor C ((i : ℤ)+1)).map ((homologyFunctor C i).map (u j)) ≫ z =
        z ≫ v j) → z = 0

variable {u v}

lemma Unobstructed.low {d : ℕ} (h : Unobstructed u v (d+1)) :
    Unobstructed (fun j => (Postnikov.low d).map (u j)) v d := by
  intro i hi hd z hz
  let s := singleFunctor C ((i : ℤ)+1)
  let H := homologyFunctor C i
  have hι := cohom_low d i X (Int.ofNat_le.mpr hd)
  let e := s.mapIso (asIso (H.map (inclusion d X)))
  have he (j : ι) : e.hom ≫ s.map (H.map (u j)) =
      s.map (H.map ((Postnikov.low d).map (u j))) ≫ e.hom := by
    simp only [e,Functor.mapIso_hom,asIso_hom,← Functor.map_comp,natural_low]
  have hh : e.inv ≫ z = 0 := by
    apply h i hi (by omega)
    intro j
    rw [← cancel_epi e.hom,← Category.assoc,he,Category.assoc,e.hom_inv_id_assoc]
    rw [← Category.assoc,e.hom_inv_id_assoc]
    exact hz j
  rw [← e.hom_inv_id_assoc z,hh,comp_zero]

lemma extend_step (n : ℤ) [X.IsLE (n+1)] (g : (low n).obj X ⟶ Y)
    (hz : connecting n X ≫ g = 0) :
    ∃ f : X ⟶ Y, inclusion n X ≫ f = g := by
  have hz' : boundary n X ≫ g = 0 := by
    rw [← cancel_epi (corner n X).hom,← Category.assoc,comp_zero]
    exact hz
  obtain ⟨f,hf⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ (distinguished n X)) g hz'
  exact ⟨f,hf.symm⟩

lemma extend_action {d : ℕ} [X.IsLE ((d : ℤ)+1)]
    (h : Unobstructed u v (d+1)) (g : (low d).obj X ⟶ Y)
    (hg : ∀ j, (low d).map (u j) ≫ g = g ≫ v j) :
    ∃ f : X ⟶ Y, inclusion d X ≫ f = g := by
  apply extend_step
  apply h (d+1) (by omega) le_rfl
  intro j
  change (singleFunctor C ((d : ℤ)+1+1)).map
    ((homologyFunctor C ((d : ℤ)+1)).map (u j)) ≫ _ = _
  rw [connecting_natural_assoc,hg,Category.assoc]

end IsoComm.V19.Postnikov
