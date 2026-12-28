import Proof.V19CovEdgeBottom

/-!
# Detection after removing all terms of strict depth
-/

noncomputable section
namespace IsoComm.V19.Edge
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated
open DerivedCategory Hyper
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{max u v} C]
variable (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b]
variable (N : C) (a : ℤ) {ι : Type*} (T : ι → (K ⟶ K))

lemma bottom_inj (ht : Subsingleton
    ((singleFunctor C a).obj N ⟶ Q.obj (tail K b)))
    (f : (singleFunctor C a).obj N ⟶ Q.obj K)
    (h : f ≫ Q.map (lower K b) = 0) : f = 0 := by
  obtain ⟨g,rfl⟩ := lift K b N a f h
  rw [ht.elim g 0,zero_comp]

lemma exact_degree
    (hr : ∀ g : N ⟶ K.X b, (∀ i, g ≫ (T i).f b = 0) → g = 0)
    (f : (singleFunctor C b).obj N ⟶ Q.obj K)
    (h : ∀ i, f ≫ Q.map (T i) = 0) : f = 0 := by
  have ht : Subsingleton ((singleFunctor C b).obj N ⟶ Q.obj (tail K b)) :=
    subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE (single b N) (tail K b) b (b+1) (by omega)
  apply bottom_inj K b N b ht f
  let F := singleFunctor C b
  let g := F.preimage (X := N) (Y := K.X b) (f ≫ Q.map (lower K b))
  have hg : F.map g = f ≫ Q.map (lower K b) := F.map_preimage _
  have h' : ∀ i, g ≫ (T i).f b = 0 := by
    intro i
    apply F.map_injective
    rw [F.map_comp,F.map_zero,hg,Category.assoc]
    change f ≫ Q.map (lower K b) ≫ (singleFunctor C b).map ((T i).f b) = _
    rw [← lower_comm_Q,← Category.assoc,h,zero_comp]
  rw [← hg,hr g h',F.map_zero]

theorem edge (s : ℕ) (hs : b + s = a)
    (hv : ∀ j : ℤ, b ≤ j → j < a → ∀ t : ℤ, t = a ∨ t = a-1 →
      Subsingleton ((singleFunctor C t).obj N ⟶ (singleFunctor C j).obj (K.X j)))
    (hr : ∀ g : N ⟶ K.X a, (∀ i, g ≫ (T i).f a = 0) → g = 0)
    (f : (singleFunctor C a).obj N ⟶ Q.obj K)
    (h : ∀ i, f ≫ Q.map (T i) = 0) : f = 0 := by
  induction s generalizing b K with
  | zero =>
    have he : a = b := by omega
    clear hs
    subst a
    exact exact_degree K b N T hr f h
  | succ s ih =>
    have hba : b < a := by omega
    have h₀ : f ≫ Q.map (lower K b) = 0 := (hv b le_rfl hba a (.inl rfl)).elim _ _
    obtain ⟨g,rfl⟩ := lift K b N a f h₀
    suffices g = 0 by rw [this,zero_comp]
    refine ih (tail K b) (b+1) (fun i => tailMap K b (T i)) (by omega) ?_ ?_ g ?_
    · intro j hj hj' t ht
      have : Subsingleton ((singleFunctor C t).obj N ⟶ (singleFunctor C j).obj (K.X j)) :=
        hv j (by omega) hj' t ht
      exact (Iso.homCongr (Iso.refl _) ((singleFunctor C j).mapIso
        (tailIso K b j (by omega)))).subsingleton
    · intro l hl
      let e := tailIso K b a hba.ne'
      apply (cancel_mono e.hom).mp
      rw [zero_comp]
      apply hr
      intro i
      rw [Category.assoc,← tail_naturality K b (T i) a hba.ne',← Category.assoc,hl,zero_comp]
    · intro i
      apply tail_inj K b N a (hv b le_rfl hba _ (.inr rfl))
      rw [Category.assoc,← Q.map_comp,tailMap_comm,Q.map_comp,← Category.assoc,h]

end IsoComm.V19.Edge
