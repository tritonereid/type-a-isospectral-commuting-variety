import Proof.V19CxGood
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-! Exactness of restricted injective resolutions on every affine open. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {M A : X.Modules}

private lemma shift_core (T : ShortComplex X.Modules) (hT : T.Exact)
    (f : A ⟶ T.X₁) (hf : f ≫ T.f = 0) (he : (ShortComplex.mk _ _ hf).Exact)
    [Mono f] (ha : Good A) (ht : Flasque T.X₁) :
    Good T.cycles ∧ ∀ U : X.Opens, IsAffineOpen U → Function.Surjective (T.toCycles.app U) := by
  have h : f ≫ T.toCycles = 0 := by
    rw [← cancel_mono T.iCycles, Category.assoc, T.toCycles_i, hf, zero_comp]
  let φ : ShortComplex.mk _ _ h ⟶ ShortComplex.mk _ _ hf :=
    ⟨𝟙 _,𝟙 _,T.iCycles,by simp,by simp⟩
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₁))
  have : Mono φ.τ₃ := inferInstanceAs (Mono T.iCycles)
  have hs : (ShortComplex.mk _ _ h).ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr he
      mono_f := inferInstanceAs (Mono f)
      epi_g := hT.epi_toCycles }
  exact ⟨good_cokernel hs ha ht,onto_affine hs ha ht⟩

abbrev piece (I : InjectiveResolution M) (d : ℕ) :=
  ShortComplex.mk _ _ (I.complex_d_comp d)

theorem shift (I : InjectiveResolution M) (hM : Good M) (d : ℕ) :
    Good (piece I d).cycles ∧ ∀ U : X.Opens, IsAffineOpen U →
      Function.Surjective ((piece I d).toCycles.app U) := by
  induction d with
  | zero =>
    exact shift_core _ (I.exact_succ 0) _ _ I.exact₀ hM (injective_flasque _)
  | succ d ih =>
    let T := piece I d
    have he : (ShortComplex.mk _ _ T.iCycles_g).Exact :=
      ShortComplex.exact_of_f_is_kernel _ T.cyclesIsKernel
    exact shift_core _ (I.exact_succ (d+1)) _ _ he ih.1 (injective_flasque _)

lemma kernel_app {S : ShortComplex X.Modules} (h : S.Exact) (hf : Mono S.f) (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (h.map_of_mono_of_preservesKernel (atOpen U) hf inferInstance)

theorem exact_zero (I : InjectiveResolution M) (U : X.Opens) :
    Function.Exact ((I.ι.f 0).app U) ((I.cocomplex.d 0 1).app U) :=
  kernel_app I.exact₀ (inferInstanceAs (Mono (I.ι.f 0))) U

theorem exact_affine [M.IsQuasicoherent] (I : InjectiveResolution M)
    (U : X.Opens) (hU : IsAffineOpen U) (d : ℕ) :
    Function.Exact ((I.cocomplex.d d (d+1)).app U)
      ((I.cocomplex.d (d+1) (d+2)).app U) := by
  let T := piece I d
  have he : (ShortComplex.mk _ _ T.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ T.cyclesIsKernel
  intro x
  change T.g.app U x = 0 ↔ x ∈ Set.range (T.f.app U)
  rw [← T.toCycles_i]
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := (kernel_app he (inferInstanceAs (Mono T.iCycles)) U x).mp hx
    obtain ⟨y,hy⟩ := (shift I (qc_good M) d).2 U hU v
    exact ⟨y,(congrArg (T.iCycles.app U) hy).trans hv⟩
  rintro ⟨y,rfl⟩
  exact (kernel_app he (inferInstanceAs (Mono T.iCycles)) U _).mpr ⟨T.toCycles.app U y,rfl⟩

end IsoComm.V19.Cech.Direct

