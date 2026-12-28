import Proof.WordPoly

/-!
# Coalescing a pair of slots

When two slots are identified, two words give the same powers of x
and the matrix variables exactly when they lie on a common pair row.
The remaining y-coefficient is the row sum restricted to its hyperplane.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ} {m q : Word n r D} {i j : Fin n}

def collapse (i j : Fin n) : VarsR n r → VarsR n r
  | .inl (a,k) => gVar a (CRT.merge (i,j) k)
  | .inr (.inl k) => xVar (CRT.merge (i,j) k)
  | .inr (.inr k) => yVar (CRT.merge (i,j) k)

def fused (m : Word n r D) (i j : Fin n) := m.exps.mapDomain (Pivot.colour i j)

lemma fused_collapse (m : Word n r D) (i j : Fin n) :
    m.exps.mapDomain (collapse i j) = m.fused i j := by
  apply Finsupp.mapDomain_congr rfl
  rintro (⟨a,k⟩|k|k) h
  · rfl
  · rfl
  exact absurd (m.exps_y k) (Finsupp.mem_support_iff.mp h)

@[simp] lemma fused_y (m : Word n r D) (i j k : Fin n) : m.fused i j (yVar k) = 0 := by
  rw [fused,Pivot.colour_y,exps_y]

private theorem indicator_pair {a b c d : Fin r}
    (h : ∀ s, (if s = a then 1 else 0) + (if s = b then 1 else 0) =
      (if s = c then 1 else 0) + (if s = d then 1 else 0)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha := h a
  have hb := h b
  have hc := h c
  have hd := h d
  grind

private theorem missing_x (hij : i ≠ j) (m : Word n r D) :
    m.fused i j (xVar j) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨(⟨a,k⟩|k|k),h⟩ <;> simp [Pivot.colour,xVar,gVar,yVar] at h
  grind

private theorem missing_g (hij : i ≠ j) (m : Word n r D) (a : Fin r) :
    m.fused i j (gVar a j) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨(⟨b,k⟩|k|k),h⟩ <;> simp [Pivot.colour,xVar,gVar,yVar] at h
  grind

theorem fused_iff (hij : i ≠ j) :
    q ∈ m.Row i j ↔ m.fused i j = q.fused i j := by
  rw [mem_row]
  constructor
  · rintro ⟨he,hx,hc⟩
    ext (⟨a,k⟩|k|k)
    · change m.fused i j (gVar a k) = q.fused i j (gVar a k)
      by_cases hj : k = j
      · subst k
        rw [missing_g hij,missing_g hij]
      by_cases hi : k = i
      · subst k
        rw [fused,fused,Pivot.colour_g_pair i j hij,Pivot.colour_g_pair i j hij]
        simp only [exps_g]
        rcases hc with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f]
        exact add_comm _ _
      rw [fused,fused,Pivot.colour_g i j _ _ hi hj,Pivot.colour_g i j _ _ hi hj,
        exps_g,exps_g,(he k hi hj).2]
    · change m.fused i j (xVar k) = q.fused i j (xVar k)
      by_cases hj : k = j
      · subst k
        rw [missing_x hij,missing_x hij]
      by_cases hi : k = i
      · subst k
        rw [fused,fused,Pivot.colour_x_pair i j hij,Pivot.colour_x_pair i j hij]
        exact hx.symm
      rw [fused,fused,Pivot.colour_x i j _ hi hj,Pivot.colour_x i j _ hi hj,
        exps_x,exps_x,(he k hi hj).1]
    · exact (fused_y m i j k).trans (fused_y q i j k).symm
  · intro h
    unfold fused at h
    refine ⟨?_,?_,indicator_pair ?_⟩
    · intro k hi hj
      have hx := DFunLike.congr_fun h (xVar k)
      rw [Pivot.colour_x i j _ hi hj,Pivot.colour_x i j _ hi hj] at hx
      have hc := DFunLike.congr_fun h (gVar (q.c k) k)
      rw [Pivot.colour_g i j _ _ hi hj,Pivot.colour_g i j _ _ hi hj] at hc
      exact ⟨Fin.ext hx.symm,by simpa using hc⟩
    · have hx := DFunLike.congr_fun h (xVar i)
      rw [Pivot.colour_x_pair i j hij,Pivot.colour_x_pair i j hij] at hx
      exact hx.symm
    · intro a
      have hc := DFunLike.congr_fun h (gVar a i)
      rw [Pivot.colour_g_pair i j hij,Pivot.colour_g_pair i j hij] at hc
      exact hc.symm

lemma rename_y (P : CRT.Ring n) (i j : Fin n) :
    rename (collapse i j) (rename yVar P) =
      rename (yVar (r := r)) (CRT.restrict (i,j) P) := by
  have he : (rename (R := ℂ) (collapse (r := r) i j)).comp (rename yVar) =
      (rename yVar).comp (CRT.restrict (i,j)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply,rename_X,CRT.restrict_X]
    rfl
  exact DFunLike.congr_fun he P

theorem sub_collapse (F : Family n r D) (i j : Fin n) :
    Project.substPoly (yEmbedding n r) (rename (collapse i j) (poly F)) =
      ∑ m, monomial (m.fused i j) (CRT.restrict (i,j) (F m)) := by
  rw [poly,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul,rename_y,rename_monomial,fused_collapse,sub_mono (fused_y m i j)]

theorem res_collapse (F : Family n r D) (m : Word n r D) (hij : i ≠ j) :
    (Project.substPoly (yEmbedding n r) (rename (collapse i j) (poly F))).coeff (m.fused i j) =
      CRT.restrict (i,j) (Res F m i j) := by
  rw [sub_collapse,coeff_sum,Res,map_sum]
  simp only [coeff_monomial]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp [fused_iff hij]

theorem collapse_zero_iff (F : Family n r D) (hij : i ≠ j) :
    rename (collapse i j) (poly F) = 0 ↔
      ∀ m, X j - X i ∣ Res F m i j := by
  constructor
  · intro h m
    apply (CRT.diff_dvd_iff (i,j) _).mpr
    rw [← res_collapse F m hij,h,map_zero]
    rfl
  intro h
  apply sub_inj
  rw [map_zero]
  apply MvPolynomial.ext
  intro q
  by_cases hq : ∃ m : Word n r D, q = m.fused i j
  · obtain ⟨m,rfl⟩ := hq
    rw [res_collapse F m hij]
    exact (CRT.diff_dvd_iff (i,j) _).mp (h m)
  rw [sub_collapse,coeff_sum, AddMonoidAlgebra.coeff_zero,zero_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [coeff_monomial,ite_eq_right (fun he => hq ⟨m,he⟩)]

end IsoComm.Chart.Word
