import Proof.V24TautMark

/-!
# Translation of the free spectator coordinates

All active and all ordered coordinates remain fixed. We translate the
first coordinate of every free auxiliary point by the same scalar.
This operation commutes with every graph evaluation for the given face.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open MvPolynomial

def shift (n : ℕ) (D : Finset (Fin m)) (a : ℂ) : R n m →ₐ[ℂ] R n m :=
  aeval (fun
    | .inl j => X (.inl j)
    | .inr (.inl j) => if j ∈ D then px n j else px n j + C a
    | .inr (.inr j) => py n j)

lemma shift_px (n : ℕ) (D : Finset (Fin m)) (a : ℂ) (i : Fin m) :
    shift n D a (px n i) = if i ∈ D then px n i else px n i + C a := aeval_X _ _

lemma shift_zx (D : Finset (Fin m)) (a : ℂ) (k : Fin n) :
    shift n D a (zx m k) = zx m k := aeval_X _ _

lemma shift_zy (D : Finset (Fin m)) (a : ℂ) (k : Fin n) :
    shift n D a (zy m k) = zy m k := aeval_X _ _

lemma shift_cancel (D : Finset (Fin m)) (a : ℂ) (p : R n m) :
    shift n D a (shift n D (-a) p) = p := by
  suffices (shift n D a).comp (shift n D (-a)) = AlgHom.id ℂ _ from DFunLike.congr_fun this p
  apply algHom_ext
  rintro (k|k|k)
  · simp [shift]
  · by_cases hk : k ∈ D <;> simp [shift,hk,px]
  · simp [shift,py]

lemma shift_eval {c : Labels n m} (hc : Valid D c) (a : ℂ) (p : R n m) :
    ev c (shift n D a p) = shift n D a (ev c p) := by
  suffices (ev c).comp (shift n D a) = (shift n D a).comp (ev c) from DFunLike.congr_fun this p
  apply algHom_ext
  rintro (k|k|k)
  · simp [shift,repl]
  · by_cases hk : k ∈ D
    · obtain ⟨l,h⟩ := hc.active k hk
      simp [shift,hk,px,repl,h,varX]
    · simp [shift,hk,px,repl,hc.free k hk,varX]
  · by_cases hk : k ∈ D
    · obtain ⟨l,h⟩ := hc.active k hk
      simp [shift,py,repl,h,varY]
    · simp [shift,py,repl,hc.free k hk,varY]

def translate (n : ℕ) (D : Finset (Fin m)) (a : ℂ) : ZEndo m n where
  hom := (exchange n m).toAlgHom.comp ((shift n D a).comp (exchange m n).toAlgHom)
  fst k := by
    change exchange n m (shift n D a (exchange m n (px m k))) = _
    rw [exchange_px,shift_zx,exchange_zx]
  snd k := by
    change exchange n m (shift n D a (exchange m n (py m k))) = _
    rw [exchange_py,shift_zy,exchange_zy]

lemma translate_exchange (D : Finset (Fin m)) (a : ℂ) (p : R n m) :
    (translate n D a).hom (exchange n m p) = exchange n m (shift n D a p) := by
  change exchange n m (shift n D a ((exchange n m).symm (exchange n m p))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma translate_cancel (D : Finset (Fin m)) (a : ℂ) (x : U S) :
    (translate n D a).act S ((translate n D (-a)).act S x) = x := by
  refine act_cancel _ _ (fun p => ?_) x
  obtain ⟨p,rfl⟩ := (exchange n m).surjective p
  rw [translate_exchange,translate_exchange,shift_cancel]

lemma translate_comm {c : Labels n m} (hc : Valid D c) (a : ℂ) (x : U S) :
    (place c).act S ((translate n D a).act S x) =
      (translate n D a).act S ((place c).act S x) := by
  let θ : ZEndo m n :=
    ⟨(place c).hom.comp (translate n D a).hom,
      fun k => by rw [AlgHom.comp_apply,(translate n D a).fst,(place c).fst],
      fun k => by rw [AlgHom.comp_apply,(translate n D a).snd,(place c).snd]⟩
  refine (act_comp _ _ θ (fun _ => rfl) _).trans (act_comp _ _ θ ?_ _).symm
  intro p
  obtain ⟨p,rfl⟩ := (exchange n m).surjective p
  change _ = (place c).hom ((translate n D a).hom (exchange n m p))
  rw [place_hom,translate_exchange,translate_exchange,place_hom,shift_eval hc]

lemma translate_preserves (D : Finset (Fin m)) (a : ℂ) :
    incidence S D ≤ (incidence S D).comap ((translate n D a).act S) := by
  intro x hx c hc
  rw [translate_comm hc,mem_incidence.mp hx c hc,map_zero]

end IsoComm.V23.Taut
