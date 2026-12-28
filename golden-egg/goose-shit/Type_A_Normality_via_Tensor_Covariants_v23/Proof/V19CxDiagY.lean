import Proof.V19CxBockApply
import Proof.V19DepthVanish
import Proof.V19CxGlobalEquiv

/-!
# Eliminating the dependent second coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Incidence Matrix

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

def cut (n : ℕ) : R n m →ₐ[ℂ] R n m :=
  (swap n m).symm.toAlgHom.comp ((closeX rep D n).comp (swap n m).toAlgHom)

lemma cut_apply (p : R n m) : cut rep D n p = (swap n m).symm
    (closeX rep D n (swap n m p)) := rfl

@[simp] lemma cut_zx (i : Fin n) : cut rep D n (zx m i) = zx m i := by
  simp [cut_apply,swap_symm]

@[simp] lemma cut_zy (i : Fin n) : cut rep D n (zy m i) = zy m i := by
  simp [cut_apply,swap_symm]

@[simp] lemma cut_px (n : ℕ) (i : Fin m) : cut rep D n (px n i) = px n i := by
  simp [cut_apply,swap_symm]

@[simp] lemma cut_py (n : ℕ) (i : Fin m) :
    cut rep D n (py n i) = py n (root rep D i) := by
  simp [cut_apply,swap_symm]

@[simp] lemma cut_dx (n : ℕ) (i : Fin m) : cut rep D n (dx n rep i) = dx n rep i := by
  simp [dx]

@[simp] lemma cut_power (n : ℕ) :
    cut rep D n (delta n (powers m)) = delta n (powers m) := by
  simp only [delta,vandermonde_eq,det_vandermonde,map_prod,map_sub,cut_px]

lemma cut_idem (hr : ∀ i ∈ D, rep i ∉ D) (p : R n m) :
    cut rep D n (cut rep D n p) = cut rep D n p := by
  have he : (cut rep D n).comp (cut rep D n) = cut rep D n := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change cut rep D n (cut rep D n (zx m i)) = cut rep D n (zx m i)
      simp
    · change cut rep D n (cut rep D n (zy m i)) = cut rep D n (zy m i)
      simp
    · change cut rep D n (cut rep D n (px n k)) = cut rep D n (px n k)
      simp
    · change cut rep D n (cut rep D n (py n k)) = cut rep D n (py n k)
      by_cases hk : k ∈ D
      · simp [root,hk,hr k hk]
      · simp [root,hk]
  exact DFunLike.congr_fun he p

lemma cut_both (p : R n m) : closeX rep D n (cut rep D n p) = closeBoth rep D n p := by
  have he : (closeX rep D n).comp (cut rep D n) = closeBoth rep D n := by
    apply MvPolynomial.algHom_ext
    rintro ((i|i)|(k|k))
    · change closeX rep D n (cut rep D n (zx m i)) = closeBoth rep D n (zx m i)
      simp
    · change closeX rep D n (cut rep D n (zy m i)) = closeBoth rep D n (zy m i)
      simp
    · change closeX rep D n (cut rep D n (px n k)) = closeBoth rep D n (px n k)
      simp
    · change closeX rep D n (cut rep D n (py n k)) = closeBoth rep D n (py n k)
      simp
  exact DFunLike.congr_fun he p

lemma diffs_ideal (n : ℕ) : Ideal.ofList (diffs n rep D) = Ideal.span (dy n rep '' ↑D) := by
  unfold Ideal.ofList diffs
  congr 1
  ext x
  simp [Set.mem_image]

lemma mem_diffs (hr : ∀ i ∈ D, rep i ∉ D) (p : R n m) :
    p ∈ Ideal.ofList (diffs n rep D) ↔ cut rep D n p = 0 := by
  rw [diffs_ideal,mem_criterion rep D hr (swap n m) (dy n rep)
    (fun i => by simp [dx,dy]),cut_apply,map_eq_zero_iff _ (swap n m).symm.injective]

lemma dx_ne (n : ℕ) {i : Fin m} (hi : i ≠ rep i) : dx n rep i ≠ 0 := by
  rw [dx,sub_ne_zero]
  exact fun h => hi (Sum.inl.inj (Sum.inr.inj (MvPolynomial.X_injective h)))


lemma close_single_div (i : Fin m) (hi : i ≠ rep i) (p : R n m) :
    closeX rep {i} n p = 0 ↔ dx n rep i ∣ p := by
  have hr : ∀ k ∈ ({i} : Finset (Fin m)), rep k ∉ ({i} : Finset (Fin m)) := by simp [hi.symm]
  have h := mem_criterion rep {i} hr (AlgEquiv.refl : R n m ≃ₐ[ℂ] R n m)
    (dx n rep) (fun _ => rfl) p
  simpa [Ideal.mem_span_singleton] using h.symm

lemma close_single_other (n : ℕ) (hr : ∀ i ∈ D, rep i ∉ D)
    {i j : Fin m} (hi : i ∈ D) (hj : j ∈ D) (hji : j ≠ i) :
    closeX rep {i} n (dx n rep j) ≠ 0 := by
  have hne : rep j ≠ i := fun e => hr j hj (e.symm ▸ hi)
  rw [show closeX rep {i} n (dx n rep j) = dx n rep j by simp [dx,root,hji,hne]]
  exact dx_ne _ _ (fun h => hr j hj (h ▸ hj))

lemma solve_relations (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    (g : Fin m → R n m)
    (he : ∀ i ∈ D, ∀ j ∈ D, dx n rep i * cut rep D n (g j) = dx n rep j * cut rep D n (g i))
    (hs : ∀ i : Fin m, D = {i} → closeBoth rep D n (g i) = 0) :
    ∃ p : R n m, ∀ i ∈ D, dx n rep i * cut rep D n p = cut rep D n (g i) := by
  obtain ⟨i,hi⟩ := hd
  have hne : i ≠ rep i := fun h => hr i hi (h ▸ hi)
  have hzero : closeX rep {i} n (cut rep D n (g i)) = 0 := by
    by_cases h : ∃ j ∈ D, j ≠ i
    · obtain ⟨j,hj,hji⟩ := h
      have ht := congrArg (closeX rep {i} n) (he i hi j hj)
      rw [map_mul,map_mul,(close_single_div rep i hne _).mpr (dvd_refl _),zero_mul] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left (close_single_other rep D n hr hi hj hji)
    · have hsi : D = {i} := by
        ext j
        rw [Finset.mem_singleton]
        exact ⟨fun hj => by_contra fun e => h ⟨j,hj,e⟩,fun e => e.symm ▸ hi⟩
      rw [← hsi,cut_both]
      exact hs i hsi
  obtain ⟨p,hp⟩ := (close_single_div rep i hne _).mp hzero
  have hcut := congrArg (cut rep D n) hp
  rw [cut_idem rep D hr,map_mul,cut_dx] at hcut
  refine ⟨p,fun j hj => mul_left_cancel₀ (dx_ne rep n hne) ?_⟩
  rw [mul_left_comm,← hcut,he i hi j hj]


end IsoComm.V19.Hilb.Curve
