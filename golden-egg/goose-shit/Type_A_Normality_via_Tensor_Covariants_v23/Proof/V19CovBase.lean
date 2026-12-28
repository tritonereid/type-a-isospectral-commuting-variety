import Proof.GraphLift

/-!
# Tensor covariants on the diagonal, §1

Use the simultaneous weight basis of the standard tensor power. Both words of
a coefficient record *ordered* slots. Rows are outputs, columns are inputs.
The coefficient ring consists of polynomials in the ordered eigenvalues.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Matrix
variable {n m : ℕ}

/-- Lemma 1.3, on the integral closure, before any normality result. -/
theorem lemma13 (n : ℕ) : Submodule.span ℂ (entries (rho n)) = ⊤ := entry_spanning n

lemma coeff_ext {A B : Coeff n}
    (h : ∀ p : Param n, eval (Sum.elim p.2.1 p.2.2) A = eval (Sum.elim p.2.1 p.2.2) B) :
    A = B := by
  apply MvPolynomial.funext
  intro z
  let p : Param n := (1,fun i => z (.inl i),fun i => z (.inr i))
  have he : z = Sum.elim p.2.1 p.2.2 := by funext a; cases a <;> rfl
  rw [he,h p]

lemma rep_unique {T : TensorCov n m} {F G : Entries n m}
    (hF : Represents T F) (hG : Represents T G) : F = G := by
  funext r s
  exact coeff_ext fun p => (hF r s p).trans (hG r s p).symm

def diag (n m : ℕ) : TensorCov n m →ₗ[ℂ] Entries n m where
  toFun T := (exists_entries T).choose
  map_add' T U := by
    apply rep_unique (exists_entries (T+U)).choose_spec
    intro r s p
    simp only [Pi.add_apply,map_add,(exists_entries T).choose_spec r s p,
      (exists_entries U).choose_spec r s p,view_add_entry]
  map_smul' c T := by
    apply rep_unique (exists_entries (c • T)).choose_spec
    intro r s p
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_C_mul, map_mul, eval_C,
      (exists_entries T).choose_spec r s p]
    change c * _ = atPoint p (c • T.val r s)
    rw [map_smul,smul_eq_mul,view_apply]

theorem diag_rep (T : TensorCov n m) : Represents T (diag n m T) :=
  (exists_entries T).choose_spec

theorem diag_injective (n m : ℕ) : Function.Injective (diag n m) := by
  intro T S h
  apply view_injective
  intro p
  exact Matrix.ext fun r s => by rw [← diag_rep T,← diag_rep S,h]

def eigenMap (n : ℕ) : Coeff n →ₐ[ℂ] Norm n :=
  aeval (Sum.elim (fun i => algebraMap (Coord n) (Norm n) (eigA i))
    (fun i => algebraMap (Coord n) (Norm n) (eigB i)))

theorem eigen_fixed (P : Coeff n) (g : GL (Fin n) ℂ) :
    rho n g (eigenMap n P) = eigenMap n P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [eigenMap]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,hP]
    cases i <;> simp only [eigenMap,aeval_X,Sum.elim_inl,Sum.elim_inr,rho_base] <;> rfl

theorem eigen_eval (P : Coeff n) (p : Param n) :
    atPoint p (eigenMap n P) = eval (Sum.elim p.2.1 p.2.2) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [eigenMap]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,map_mul,hP,map_mul,eval_X]
    cases i <;> simp only [eigenMap,aeval_X,Sum.elim_inl,Sum.elim_inr,atPoint_base] <;> rfl

def times {N : Type*} [CommRing N] [Algebra ℂ N] {ρ : Action n ℂ N}
    (z : N) (hz : ∀ g, ρ g z = z) (T : space ρ m) : space ρ m :=
  ⟨z • T.val,by
    intro g
    have e : (ρ g).mapMatrix (z • T.val) = z • (ρ g).mapMatrix T.val := by
      ext r s
      change ρ g (z * T.val r s) = z * ρ g (T.val r s)
      rw [map_mul,hz]
    rw [e,Matrix.mul_smul,Matrix.smul_mul,T.property g]⟩

lemma diag_times (P : Coeff n) (T : TensorCov n m) :
    diag n m (times _ (eigen_fixed P) T) = P • diag n m T := by
  apply rep_unique (diag_rep _)
  intro r s p
  change eval _ (P * diag n m T r s) = atPoint p (eigenMap n P * T.val r s)
  rw [map_mul,diag_rep T r s p,map_mul,eigen_eval,view_apply]

/-- The image of the Hom space (1) under restriction to diagonal pairs. -/
def cov (n m : ℕ) : Submodule (Coeff n) (Entries n m) where
  carrier := Set.range (diag n m)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by rintro _ _ ⟨T,rfl⟩ ⟨U,rfl⟩; exact ⟨T+U,map_add _ _ _⟩
  smul_mem' := by rintro P _ ⟨T,rfl⟩; exact ⟨_,diag_times P T⟩

theorem mem_cov {F : Entries n m} :
    F ∈ cov n m ↔ ∃ T : TensorCov n m, diag n m T = F := Iff.rfl

theorem cov_matching {F : Entries n m} (hF : F ∈ cov n m) {r s} (hne : F r s ≠ 0) :
    ∃ σ : Perm (Fin m), targets σ s = r := by
  obtain ⟨T,rfl⟩ := mem_cov.mp hF
  by_contra h
  apply hne
  apply (diag_rep T).zero
  intro p
  by_contra h'
  obtain ⟨σ,_,hσ⟩ := matching T p r s h'
  exact h ⟨_,hσ⟩

instance covFinite (n m : ℕ) : Module.Finite (Coeff n) (cov n m) := by infer_instance

theorem covEquiv_bijective (n m : ℕ) :
    Function.Bijective (fun T : TensorCov n m =>
      (⟨diag n m T, mem_cov.mpr ⟨T,rfl⟩⟩ : cov n m)) := by
  refine ⟨fun T S h => diag_injective n m (congrArg Subtype.val h),?_⟩
  rintro ⟨F,hF⟩
  obtain ⟨T,rfl⟩ := mem_cov.mp hF
  exact ⟨T,rfl⟩

/-- A permutation of the inputs, decorated with a polynomial in the outputs. -/
def graph (σ : Perm (Fin m)) (H : TestPoly n m) : Entries n m :=
  fun r s => if s = r ∘ σ then pull r H else 0

/-- Induction by decorated permutations and addition. -/
def generated (n m : ℕ) : Prop :=
  ∀ {P : Entries n m → Prop}, (∀ σ H, P (graph σ H)) →
    (∀ F G, P F → P G → P (F + G)) → ∀ {F : Entries n m}, F ∈ cov n m → P F

def pAct (H : TestPoly n m) (F : Entries n m) : Entries n m :=
  fun r s => pull r H * F r s

def qAct (H : TestPoly n m) (F : Entries n m) : Entries n m :=
  fun r s => pull s H * F r s

def permAct (σ : Perm (Fin m)) (F : Entries n m) : Entries n m :=
  fun r s => F r (targets σ.symm s)

def symCov (n m : ℕ) : Submodule (Coeff n) (Entries n m) where
  carrier := { F | F ∈ cov n m ∧ ∀ σ : Perm (Fin m), permAct σ F = F }
  zero_mem' := ⟨(cov n m).zero_mem,fun _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF,hF'⟩ ⟨hG,hG'⟩
    exact ⟨(cov n m).add_mem hF hG,fun σ => congrArg₂ (· + ·) (hF' σ) (hG' σ)⟩
  smul_mem' := by
    rintro P F ⟨hF,hF'⟩
    exact ⟨(cov n m).smul_mem _ hF,fun σ => congrArg (P • ·) (hF' σ)⟩

lemma pull_base (P : Coeff n) (f : Word n m) :
    pull f (rename Sum.inl P) = P := by
  rw [pull,rename_rename]
  change rename id P = P
  rw [rename_id]; rfl

def poly (n m : ℕ) : Submodule (Coeff n) (Family n m) where
  carrier := { F | ∃ H : TestPoly n m, ∀ f, pull f H = F f }
  zero_mem' := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    rintro F G ⟨H,hH⟩ ⟨K,hK⟩
    exact ⟨H+K,fun f => by rw [map_add,hH,hK]; rfl⟩
  smul_mem' := by
    rintro P F ⟨H,hH⟩
    exact ⟨rename Sum.inl P * H,fun f => by rw [map_mul,pull_base,hH]; rfl⟩

lemma mem_poly {F : Family n m} : F ∈ poly n m ↔ ∃ H : TestPoly n m, ∀ f, pull f H = F f :=
  Iff.rfl

lemma mem_symCov {F : Entries n m} : F ∈ symCov n m ↔
    F ∈ cov n m ∧ ∀ σ : Perm (Fin m), permAct σ F = F := Iff.rfl

end IsoComm.V19
