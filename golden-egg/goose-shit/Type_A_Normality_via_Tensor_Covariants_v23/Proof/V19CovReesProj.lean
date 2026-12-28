import Proof.V19CovReesOrdered
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The ordered Hilbert scheme as an explicit projective scheme

Take the projective spectrum of the alternating Rees algebra. Its
projection is proper, and each of the concrete affine rings is the
coordinate ring of its corresponding open chart.
-/

noncomputable section
namespace IsoComm.V19.Hilb.OrderedProj
open AlgebraicGeometry CategoryTheory Rees
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev scheme (n m : ℕ) : Scheme := Proj (Gr n m)

def pr₂ (n m : ℕ) : scheme n m ⟶ Spec (.of (R n m)) :=
  Proj.toSpecZero (Gr n m) ≫ Spec.map (zeroIso (altIdeal n m)).toCommRingCatIso.hom

instance proper (n m : ℕ) : IsProper (pr₂ n m) := by
  let I := altIdeal n m
  have : IsScalarTower (R n m) (piece I 0) (ReesRing I) :=
    IsScalarTower.of_algebraMap_eq (R:=R n m) (S:=piece I 0) (A:=ReesRing I) (fun _ => rfl)
  have : Algebra.FiniteType (piece I 0) (ReesRing I) :=
    .of_restrictScalars_finiteType (R n m) _ _
  unfold pr₂ Gr
  infer_instance

def chart (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Spec (.of (U S)) ⟶ scheme n m :=
  Spec.map (chartIso S).toCommRingCatIso.hom ≫
    Proj.awayι (Gr n m) (basic S) (basic_deg S) (Finset.card_pos.mpr hS)

instance chart_open (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsOpenImmersion (chart S hS) := by unfold chart; infer_instance

lemma chart_pr₂ (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    chart S hS ≫ pr₂ n m = Spec.map (CommRingCat.ofHom (inc S)) := by
  rw [chart,pr₂,Category.assoc,← Category.assoc (Proj.awayι _ _ _ _),
    Proj.awayι_toSpecZero,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun p => chartIso_scalar S p)

lemma chart_comp (h : S ⊆ T) (hS : S.Nonempty) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom) ≫
      chart S hS = chart T (hS.mono h) := by
  have he : (chartIso S).toCommRingCatIso.hom ≫
      CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap (Gr n m)
        (basic_deg (T \ S)) (basic_of_subset h)) ≫ (chartIso T).toCommRingCatIso.hom := by
    ext z : 2
    exact (chartIso_incl h z).symm
  rw [chart,← Category.assoc,← Spec.map_comp,he,Spec.map_comp,Category.assoc,
    Proj.SpecMap_awayMap_awayι]
  rfl

lemma chart_range (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    (chart S hS).opensRange = Proj.basicOpen (Gr n m) (basic S) := by
  unfold chart
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

lemma chart_cover (x : scheme n m) :
    ∃ S : Finset (Fin (count n m)), ∃ hS : S.Nonempty, x ∈ Set.range (chart S hS) := by
  have hx : x ∈ ⨆ i, Proj.basicOpen (Gr n m) (coord (span_minor n m) i) := by
    rw [Proj.iSup_basicOpen_eq_top _ _ (irrelevant (span_minor n m))]
    trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine ⟨{i},Finset.singleton_nonempty i,?_⟩
  rw [← Scheme.Hom.coe_opensRange,chart_range,basic_singleton]
  exact hi

lemma chart_inter (S T : Finset (Fin (count n m))) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : scheme n m) (hx : x ∈ Set.range (chart S hS)) (hy : x ∈ Set.range (chart T hT)) :
    x ∈ Set.range (chart (S∪T) (hS.mono Finset.subset_union_left)) := by
  rw [← Scheme.Hom.coe_opensRange,chart_range] at hx hy ⊢
  have h : basic (S∪T) ∣ basic S * basic T := by
    use basic (S ∩ T)
    rw [basic_prod,basic_prod,basic_prod,basic_prod,Finset.prod_union_inter]
  exact Proj.basicOpen_mono (Gr n m) _ _ h (by rw [Proj.basicOpen_mul]; exact ⟨hx,hy⟩)

end IsoComm.V19.Hilb.OrderedProj
