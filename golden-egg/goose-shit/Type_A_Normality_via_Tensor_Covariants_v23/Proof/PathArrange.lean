import Proof.PathMon

/-!
# Transferring local leading terms

In a sum indexed by the smaller paths, exactly the unchanged path
contributes to the specified coefficient. For two disjoint windows
the product carries the collision orders from both factors.
-/

noncomputable section
namespace IsoComm.Chart.Stair.ModulePath
open MvPolynomial

variable {n r k l N M d : ℕ}

private lemma head_of_sum {ι : Type*} (S : Finset ι) (I : ι → Idx N M)
    (F : ι → Y N) (P : PolyR N M) (a : Idx N M) (b : ι) (hb : b ∈ S)
    (hi : I b = a) (he : ∀ z ∈ S, Balanced d (I z))
    (hl : ∀ z ∈ S, z ≠ b → Lower (I z) a)
    (hp : P = ∑ z ∈ S, rename yVar (F z) * mon (I z).2 (I z).1) :
    Space d P ∧ Leading a P ∧ slice a P = F b := by
  classical
  subst P
  refine ⟨Space.sum ?_,leading_of_slice ?_,?_⟩
  · intro z hz
    refine ⟨{I z},fun _ => F z,?_,by simp [poly]⟩
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact he z hz
  · intro w hw
    rw [slice_sum]
    refine Finset.sum_eq_zero fun z hz => ?_
    rw [slice_term,ite_eq_right]
    intro e
    rw [e] at hw
    by_cases h : z = b
    · rw [h,hi] at hw
      exact irrefl _ hw
    exact irrefl _ (hw.trans (hl z hz h))
  rw [slice_sum,Finset.sum_eq_single_of_mem b hb,slice_term,hi,ite_eq_left rfl]
  intro z hz h
  rw [slice_term,ite_eq_right]
  intro e
  have hw := hl z hz h
  rw [← e] at hw
  exact irrefl _ hw

variable {p : Fin n ↪o Fin N} {t : Fin r ↪o Fin M} {q : Fin k ↪o Fin N}
  {u : Fin l ↪o Fin M} {a : Idx N M} {b : Idx n r} {c : Idx k l}

def InBlock (p : Fin n ↪o Fin N) (i j : Fin N) := i ∈ Set.range p ∧ j ∈ Set.range p

lemma along_block {P : PolyR n r} (hP : PairDivisible d P) {i j : Fin N}
    (hij : i < j) (h : InBlock p i j) (t : Fin r ↪o Fin M) :
    Along i j d (rename (inclVar p t) P) := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := h
  exact (along_of_pair hP (p.lt_iff_lt.mp hij)).incl p t

lemma Window.single (h : Window p t a b) (ha : Balanced d a) (hr : Realize d b) :
    ∃ P, Space d P ∧ Leading a P ∧ slice a P = rename p (factor (blockers b.1 b.2) b.2) ∧
      ∀ i j, i < j → InBlock p i j → Along i j d P := by
  obtain ⟨S,F,hb,hd,hl,hf,hP⟩ := hr
  let P := rename (inclVar p t) (poly S F) * tail p t a
  have he : P = ∑ z ∈ S, rename yVar (rename p (F z)) *
      mon (plug p t a z).2 (plug p t a z).1 := by
    dsimp only [P]
    rw [poly,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul,rename_y_incl,plug_mon,mul_assoc]
  obtain ⟨hp,hlp,hsp⟩ := head_of_sum S (plug p t a) (fun z => rename p (F z))
    P a b hb h.plug_eq (fun z hz => h.plug_balanced ha (hd z hz))
    (fun z hz hne => h.plug_lower (hl z hz hne)) he
  exact ⟨P,hp,hlp,hsp.trans (congrArg (rename p) hf),
    fun _ _ hij hu => (along_block hP.pair hij hu t).mul _⟩

lemma Window.double (h : Window p t a b) (g : Window q u a c) (hd : ∀ i j, p i ≠ q j)
    (ha : Balanced d a) (hb : Realize d b) (hc : Realize d c) :
    ∃ P, Space d P ∧ Leading a P ∧
      slice a P = rename p (factor (blockers b.1 b.2) b.2) *
        rename q (factor (blockers c.1 c.2) c.2) ∧
      ∀ i j, i < j → InBlock p i j ∨ InBlock q i j → Along i j d P := by
  obtain ⟨S,F,hb,hdb,hlb,hf,hP⟩ := hb
  obtain ⟨T,G,hc,hdc,hlc,hg,hQ⟩ := hc
  let A := rename (inclVar p t) (poly S F)
  let B := rename (inclVar q u) (poly T G)
  let P := A * B * doubleTail p t q u a
  let I (w : Idx n r × Idx k l) := plug q u (plug p t a w.1) w.2
  let H (w : Idx n r × Idx k l) := rename p (F w.1) * rename q (G w.2)
  have he : P = ∑ w ∈ S ×ˢ T, rename yVar (H w) * mon (I w).2 (I w).1 := by
    dsimp only [P,A,B]
    rw [poly,poly,map_sum,map_sum,Finset.sum_product,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [I,H]
    rw [map_mul,map_mul,map_mul,rename_y_incl,rename_y_incl,double_mon h g hd]
    ring
  have hi : I (b,c) = a := by simp only [I,h.plug_eq,g.plug_eq]
  have hw (w) (hw : w ∈ S ×ˢ T) : Balanced d (I w) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hw
    exact (h.other g hd w.1).plug_balanced (h.plug_balanced ha (hdb _ h₁)) (hdc _ h₂)
  have hl (w) (hw : w ∈ S ×ˢ T) (hne : w ≠ (b,c)) : Lower (I w) a := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hw
    by_cases hu : w.2 = c
    · have hv : w.1 ≠ b := fun e => hne (Prod.ext e hu)
      dsimp only [I]
      rw [hu,(h.other g hd w.1).plug_eq]
      exact h.plug_lower (hlb _ h₁ hv)
    have hstep := (h.other g hd w.1).plug_lower (hlc _ h₂ hu)
    by_cases hv : w.1 = b
    · change Lower _ (plug p t a w.1) at hstep
      have he' : plug p t a w.1 = a := by rw [hv,h.plug_eq]
      exact Eq.mp (congrArg (Lower (I w)) he') hstep
    exact hstep.trans (h.plug_lower (hlb _ h₁ hv))
  obtain ⟨hp,hlp,hsp⟩ := head_of_sum _ I H P a (b,c) (Finset.mem_product.mpr ⟨hb,hc⟩)
    hi hw hl he
  refine ⟨P,hp,hlp,hsp.trans (by simp only [H,hf,hg]),?_⟩
  intro i j hij hu
  have hh : Along i j d (A * B) := by
    rcases hu with h₁|h₂
    · exact (along_block hP.pair hij h₁ t).mul _
    rw [mul_comm]
    exact (along_block hQ.pair hij h₂ u).mul _
  exact hh.mul _

end IsoComm.Chart.Stair.ModulePath
