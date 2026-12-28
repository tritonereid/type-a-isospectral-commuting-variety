import Proof.V23Actions
import Proof.V19CxRead
import Proof.V19CxMaps

/-! # Identifying the full face of the cube with the tensor intertwiners -/

noncomputable section
namespace IsoComm.V23.Last
open V19 V19.Cx V19.Polygraph Cov Coloring MvPolynomial Chart.Row
open scoped Classical
variable {n m : ℕ}

abbrev last (n m : ℕ) := Face n (Finset.univ : Finset (Fin m))

def lifted (r : Word n m) : Labels n m := Sum.inl ∘ r

def includeZ (n m : ℕ) : Coeff n →ₐ[ℂ] TestPoly n m := rename Sum.inl

theorem lift_injective (n m : ℕ) : Function.Injective (includeZ n m) :=
  rename_injective _ Sum.inl_injective

lemma restrict_all (r : Word n m) (f : TestPoly n m) :
    ev (lifted r) f = includeZ n m (Coloring.pull r f) := by
  rw [Coloring.pull,includeZ,rename_rename,ev]
  congr 2
  funext i
  rcases i with i | j | j <;> rfl

lemma valid_lifted (r : Word n m) : Cx.Valid Finset.univ (lifted r) :=
  ⟨fun k _ => ⟨r k,rfl⟩,fun k hk => (hk (Finset.mem_univ k)).elim⟩

lemma lift_all {c : Labels n m} (h : Cx.Valid Finset.univ c) :
    ∃ r, c = lifted r := by
  choose r hr using fun k => h.active k (Finset.mem_univ k)
  exact ⟨r,funext hr⟩

def collect (n m : ℕ) : Raw n m →ₗ[TestPoly n m] cov n m where
  toFun F := ⟨∑ σ,graph σ (F σ),Submodule.sum_mem _ (fun _ _ => graph_mem _ _)⟩
  map_add' F G := by
    apply Subtype.ext
    change (∑ σ,graph σ (F σ + G σ)) = (∑ σ,graph σ (F σ)) + ∑ σ,graph σ (G σ)
    simp only [graph_add,Finset.sum_add_distrib]
  map_smul' H F := by
    apply Subtype.ext
    funext r s
    change (∑ σ,graph σ (H * F σ)) r s = Coloring.pull r H * (∑ σ,graph σ (F σ)) r s
    simp only [Finset.sum_apply,Finset.mul_sum,← pAct_graph,pAct]

lemma entry_collect (r s : Word n m) (F : Raw n m) :
    Cx.entry (lifted r) (lifted s) F = includeZ n m ((collect n m F).val r s) := by
  change _ = includeZ n m ((∑ σ,graph σ (F σ)) r s)
  rw [Cx.entry,Finset.sum_apply,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : lifted s = lifted r ∘ σ ↔ s = r ∘ σ :=
    ⟨fun h => funext fun k => Sum.inl.inj (congrFun h k),fun h => by rw [h]; rfl⟩
  simp only [he,graph,restrict_all,apply_ite (includeZ n m),map_zero]

lemma kernel_collect : LinearMap.ker (collect n m) =
    rel n (Finset.univ : Finset (Fin m)) := by
  ext F
  rw [LinearMap.mem_ker,mem_rel]
  constructor
  · intro h c hc t
    obtain ⟨r,rfl⟩ := lift_all hc
    by_cases ht : ∃ s, t = lifted s
    · obtain ⟨s,rfl⟩ := ht
      rw [entry_collect,h]
      exact map_zero _
    exact Finset.sum_eq_zero fun σ _ => ite_eq_right (fun e => ht ⟨r ∘ σ,e⟩)
  · intro h
    apply Subtype.ext
    funext r s
    apply lift_injective n m
    rw [← entry_collect]
    exact (h _ (valid_lifted r) (lifted s)).trans (map_zero _).symm

lemma atom (σ : Orderings m) (H : TestPoly n m) :
    (collect n m (Pi.single σ H)).val = graph σ H := by
  change (∑ τ,graph τ ((Pi.single σ H : Raw n m) τ)) = _
  rw [Finset.sum_eq_single σ]
  · rw [Pi.single_eq_same]
  · intro τ _ h
    rw [Pi.single_eq_of_ne h,graph_zero]
  · simp

theorem collect_surj (n m : ℕ) : Function.Surjective (collect n m) := by
  intro F
  have hh : ∃ f, (collect n m f).val = F.val :=
    cov_induction (P := fun G : Entries n m => ∃ f, (collect n m f).val = G)
      (fun σ H => ⟨_,atom σ H⟩)
      (fun _ _ ⟨f,hf⟩ ⟨g,hg⟩ => ⟨f+g,by rw [map_add,← hf,← hg]; rfl⟩) F.property
  obtain ⟨f,hf⟩ := hh
  exact ⟨f,Subtype.ext hf⟩

def table (n m : ℕ) : last n m ≃ₗ[TestPoly n m] cov n m :=
  (Submodule.quotEquivOfEq _ _ kernel_collect.symm).trans
    ((collect n m).quotKerEquivOfSurjective (collect_surj n m))

lemma table_pack (F : Raw n m) : table n m (pack n Finset.univ F) = collect n m F := by
  change table n m (Submodule.Quotient.mk F) = _
  rw [table,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

lemma table_read (x : last n m) (r s : Word n m) :
    includeZ n m ((table n m x).val r s) = Cx.read x (lifted r) (lifted s) := by
  obtain ⟨F,rfl⟩ := pack_surjective n _ x
  rw [table_pack,read_pack (valid_lifted r),entry_collect]

end IsoComm.V23.Last
