import Proof.V24HyperTorsion
import Proof.V23LocalSupportMain
import Proof.V23PushforwardDerived

/-! # Hypercohomology with support for derived objects on affine schemes

Compare the actual stalk of the derived sheaf functor with vanishing tests
on the localized complex. The derived object need only be isomorphic to the
associated complex of modules.
-/

noncomputable section
namespace IsoComm.V23.Support
open CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 105000

open scoped IsoComm.V23.Affine
variable {R : CommRingCat.{0}} (p : PrimeSpectrum R)

def localizedNatural :
    localize p.asIdeal.primeCompl ≅ tilde.functor R ⋙ point p :=
  NatIso.ofComponents (fun M => (Affine.localized p M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact (Affine.localized_natural p f z).symm)

def extendPlus (K : Complex R) : CochainComplex.Plus (ModuleCat.{0} R) :=
  ⟨K.extend ComplexShape.embeddingUpNat,0,inferInstance⟩

def localizedComplex (K : Complex R) :
    image (stalk p.asIdeal K) ≅
      Q.obj (((tilde.functor R ⋙ point p).mapCochainComplexPlus.obj (extendPlus K)).obj) :=
  Q.mapIso (Affine.extendIso (localize p.asIdeal.primeCompl) K ≪≫
    (NatIso.mapHomologicalComplex (localizedNatural p) (.up ℤ)).app _)

variable (J : Ideal R) (a : ℤ)

/-- The stalk at a point of the cohomology of the derived sheaf of sections
supported on the zero locus of the ideal. -/
abbrev supportedH (Y : DerivedCategory.Plus (Spec R).Modules) :=
  (point p).obj ((homologyFunctor _ a).obj
    (DerivedCategory.Plus.ι.obj ((supported (apart J)).rightDerivedFunctorPlus.obj Y)))

theorem supported_zero [IsNoetherianRing R] (K : Complex R)
    (Y : DerivedCategory.Plus (Spec R).Modules)
    (e : Affine.associated K ≅ Y.obj)
    (h : IsZero (localH (atIdeal J p) a (image (stalk p.asIdeal K)))) :
    IsZero (supportedH p J a Y) := by
  let L := (tilde.functor R).mapCochainComplexPlus.obj (extendPlus K)
  let G := supported (apart J)
  let d : DerivedCategory.Plus.Q.obj L ≅ Y := DerivedCategory.Plus.ι.preimageIso e
  let f := DerivedCategory.Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso d)
  let g := (point p).mapDerivedCategory.mapIso f.symm ≪≫ (localSupportComplex J p (extendPlus K)).some
  have ht := derived_torsion_zero (atIdeal J p)
    (DerivedCategory.Plus.Q.obj ((tilde.functor R ⋙ point p).mapCochainComplexPlus.obj (extendPlus K))) a
      (h.of_iso (localIso _ a (localizedComplex p K).symm))
  exact ht.of_iso (((Affine.derivedH (point p) a).app _).symm ≪≫
    (homologyFunctor _ a).mapIso g)

end IsoComm.V23.Support
