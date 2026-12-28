import Proof.PathArrange

/-!
# Products of leading factors on blocks of columns
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath
open MvPolynomial
open scoped Classical

variable {n r k N M d : ℕ} {p : Fin n ↪o Fin N} {t : Fin r ↪o Fin M}
  {q : Fin k ↪o Fin N} {a : Idx N M} {b : Idx n r}

lemma Window.factor_eq (h : Window p t a b) :
    rename p (factor (blockers b.1 b.2) b.2) = localFactor (InBlock p) a := by
  rw [factor_blockers,localFactor,map_prod]
  simp only [Finset.prod_filter]
  refine Fintype.prod_of_injective p p.injective _ _ ?_ ?_
  · intro i hi
    simp [InBlock,hi]
  intro i
  rw [map_prod]
  refine Fintype.prod_of_injective p p.injective _ _ ?_ ?_
  · intro j hj
    simp [InBlock,hj]
  intro j
  have hp : InBlock p (p i) (p j) := ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  simp only [p.lt_iff_lt,hp,ite_true,apply_ite (rename p),map_one,map_pow,map_sub,
    rename_X,h.cost_eq]

lemma product_blocks (a : Idx N M) (hd : ∀ i j, p i ≠ q j) :
    localFactor (InBlock p) a * localFactor (InBlock q) a =
      localFactor (fun i j => InBlock p i j ∨ InBlock q i j) a := by
  unfold localFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hp : InBlock p i j
  · have hq : ¬ InBlock q i j := by
      intro hq
      obtain ⟨v,hv⟩ := hp.1
      obtain ⟨u,hu⟩ := hq.1
      exact hd v u (hv.trans hu.symm)
    simp [hp,hq]
  simp [hp]

lemma LocalSharp.congr {E G : Fin N → Fin N → Prop}
    (h : LocalSharp E d a) (he : ∀ i j, i < j → (E i j ↔ G i j)) :
    LocalSharp G d a := by
  obtain ⟨P,hP,hl,hh,hA⟩ := h
  refine ⟨P,hP,hl,hh.trans ?_,fun i j hij hg => hA i j hij ((he i j hij).mpr hg)⟩
  unfold localFactor
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
  simp only [he i j (Finset.mem_filter.mp hj).2]

lemma block_sharp (p : Fin n ↪o Fin N) (ha : Balanced d a)
    (hr : ∀ m (b : Idx n m), Balanced d b → Realize d b) :
    LocalSharp (InBlock p) d a := by
  obtain ⟨r,t,b,h⟩ := exists_window p a
  obtain ⟨P,hP,hl,hf,hA⟩ := h.single ha (hr _ b (h.balanced ha))
  exact ⟨P,hP,hl,hf.trans h.factor_eq,hA⟩

lemma double_sharp (p : Fin n ↪o Fin N) (q : Fin k ↪o Fin N) (hd : ∀ i j, p i ≠ q j)
    (ha : Balanced d a) (hr : ∀ m (b : Idx n m), Balanced d b → Realize d b)
    (hs : ∀ m (b : Idx k m), Balanced d b → Realize d b) :
    LocalSharp (fun i j => InBlock p i j ∨ InBlock q i j) d a := by
  obtain ⟨r,t,b,h⟩ := exists_window p a
  obtain ⟨l,u,c,g⟩ := exists_window q a
  obtain ⟨P,hP,hl,hf,hA⟩ := h.double g hd ha
    (hr _ b (h.balanced ha)) (hs _ c (g.balanced ha))
  rw [h.factor_eq,g.factor_eq,product_blocks a hd] at hf
  exact ⟨P,hP,hl,hf,hA⟩

end IsoComm.Chart.Stair.ModulePath
