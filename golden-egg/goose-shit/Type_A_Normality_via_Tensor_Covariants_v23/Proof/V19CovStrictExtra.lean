import Proof.V19CovStrictCyclic

/-!
# The additional tangent equation on the noncyclic locus

If the projected cyclic vector is an eigenvector for Y, the top image
has dimension one. Otherwise a functional separates the vector from its
Y-translate and we use the second trace equation.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {X Y C : End L V} {v : V} {cs : List k} {a : k}

lemma cyclic_image_ne (cy : CyclicPair X Y v) (hX : ∀ z, X (C z) = C (X z))
    (hY : ∀ z, Y (C z) = C (Y z)) (hC : C ≠ 0) : C v ≠ 0 := by
  intro h
  apply hC
  apply ker_eq_top.mp
  apply cy _ _ _ h
  · intro z hz
    rw [mem_ker,← hX,mem_ker.mp hz,map_zero]
  · intro z hz
    rw [mem_ker,← hY,mem_ker.mp hz,map_zero]

lemma cyclic_image_one (cy : CyclicPair X Y v) (hX : ∀ z, X (C z) = C (X z))
    (hY : ∀ z, Y (C z) = C (Y z)) (hC : C ≠ 0)
    (ha : C.range ≤ eig X a) (hy : Y (C v) ∈ Submodule.span L {C v}) :
    finrank L C.range = 1 := by
  let M := Submodule.span L {C v}
  have hv : C v ∈ M := Submodule.subset_span (Set.mem_singleton _)
  have he : X (C v) = algebraMap k L a • C v :=
    Module.End.mem_eigenspace_iff.mp (ha (mem_range_self _ _))
  have h : M.comap C = ⊤ := by
    apply cy _ _ _ hv
    · intro z hz
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (show C z ∈ M from hz)
      rw [Submodule.mem_comap,← hX,← hb,map_smul,he]
      exact M.smul_mem _ (M.smul_mem _ hv)
    · intro z hz
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (show C z ∈ M from hz)
      rw [Submodule.mem_comap,← hY,← hb,map_smul]
      exact M.smul_mem _ hy
  have he' : C.range = M := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact show z ∈ M.comap C by rw [h];exact Submodule.mem_top
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_range_self _ _))
  rw [he']
  exact finrank_span_singleton (cyclic_image_ne cy hX hY hC)

variable [FiniteDimensional L V]

lemma rank_equations {D : Derivation k L L} {u : V →+ V}
    {W : Submodule L V} {w : V} (hw : w ∈ W) (hu : Connection D u) (hY : SplitsOver k Y)
    (hp : ∀ z ∈ W, u z ∈ W) (hy : Stable W Y)
    (f : V →ₗ[L] L) (c d : L)
    (h : ∀ z ∈ W, u (Y z) - Y (u z) = c • z + d • f z • w) :
    c * (finrank L W : L) + d * f w = 0 ∧
      c * trace L W (Y.restrict hy) + d * f (Y w) = 0 := by
  let g := f.comp W.subtype
  let z : W := ⟨w,hw⟩
  let B : End L W := c • (1 : End L W) + d • g.smulRight z
  obtain ⟨ht,hb⟩ := trace_on hu hY hp hy B (fun v => h v v.property)
  obtain ⟨h₁,h₂⟩ := scalar_rank_trace (Y.restrict hy) g z c d
  exact ⟨h₁.symm.trans ht,h₂.symm.trans hb⟩

variable [CharZero L]

lemma extra_test (h : annih X cs = 0) (hY : SplitsOver k Y)
    (hc : ∀ z, Y (X z) = X (Y z)) (cy : CyclicPair X Y v) (hdef : Defective X v) :
    ∃ a ∈ cs, ∃ B : End L V, (∀ z, B (X z) = X (B z)) ∧
      ∀ {D : Derivation k L L} {u : V →+ V}, Connection D u →
        (∀ z, u (X z) = X (u z)) → ∀ c d : L,
        (∀ z ∈ eig X a, u (Y z) - Y (u z) = c • z + d • B z) → d = 0 := by
  obtain ⟨a,ha,hd⟩ := eigen_large h hc cy hdef
  let p := proj h a
  have he := Nat.lt_trans Nat.zero_lt_one hd
  have hn : Nontrivial (eig X a) := finrank_pos_iff.mp he
  obtain ⟨r,hr,hz⟩ := p.stage_last hn
  let C := p.stage r
  have hX : ∀ z, X (C z) = C (X z) := p.stage_comm (Connection.lin k X) (fun _ => rfl) r
  have hC : ∀ z, Y (C z) = C (Y z) := p.stage_comm (Connection.lin k Y) hc r
  have hle : C.range ≤ eig X a := p.stage_eig hz
  have hw : C v ∈ C.range := mem_range_self _ _
  have hne := cyclic_image_ne cy hX hC hr
  have hE : (finrank L (eig X a) : L) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  by_cases hm : Y (C v) ∈ Submodule.span L {C v}
  · have h₁ := cyclic_image_one cy hX hC hr hle hm
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one L hne
    refine ⟨a,ha,p.conv f v r,p.conv_comm f v hz,?_⟩
    intro D u hu hux c d hb
    have hrel : ∀ z ∈ eig X a, u (Y z) - Y (u z) = c • z + d • f z • C v := by
      intro z hz
      rw [hb z hz,p.conv_self _ _ _ hz]
    have heq := (rank_equations (hle hw) hu hY (hu.eigen hux a)
      (comm_eigen hc a) f c d hrel).1
    have h1 : ∀ z ∈ C.range, u z ∈ C.range := by
      rintro _ ⟨z,rfl⟩
      exact ⟨u z,(p.stage_comm hu hux r z).symm⟩
    have h2 : Stable C.range Y := by
      rintro _ ⟨z,rfl⟩
      exact ⟨Y z,(hC z).symm⟩
    have heq' := (rank_equations hw hu hY h1 h2 f c d (fun z hz => hrel z (hle hz))).1
    rw [h₁,Nat.cast_one,mul_one,hf,mul_one] at heq'
    rw [hf,mul_one] at heq
    have h' : c * ((finrank L (eig X a) : L) - 1) = 0 := by
      rw [mul_sub,mul_one,sub_eq_zero]
      exact add_right_cancel (heq.trans heq'.symm)
    have hne' : (finrank L (eig X a) : L) ≠ 1 := by exact_mod_cast hd.ne'
    have hc0 := (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hne')
    rwa [hc0,zero_add] at heq'
  · obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hm
    have hf0 : f (C v) = 0 := hker (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨a,ha,p.conv f v r,p.conv_comm f v hz,?_⟩
    intro D u hu hux c d hb
    have hrel : ∀ z ∈ eig X a, u (Y z) - Y (u z) = c • z + d • f z • C v := by
      intro z hz
      rw [hb z hz,p.conv_self _ _ _ hz]
    obtain ⟨h1,h2⟩ := rank_equations (hle hw) hu hY (hu.eigen hux a)
      (comm_eigen hc a) f c d hrel
    rw [hf0,mul_zero,add_zero] at h1
    rw [(mul_eq_zero.mp h1).resolve_right hE,zero_mul,zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_right hf

end IsoComm.V19.Hilb.Strict
