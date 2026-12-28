import Proof.V23LocalSupportBridge

/-!
# Definition 4.4 and Remark 4.6 on a Noetherian affine scheme

The sheaf functor here is the kernel of the unit for the open immersion.
Its right derived functor is computed in the category of *all* sheaves of
modules. For a point on the closed complement the displayed stalk is also
the stalk after inverse image to that complement.
-/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits V19.Cech.Balance
open scoped IsoComm.V23.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{0}} [IsNoetherianRing R] (J : Ideal R) (p : PrimeSpectrum R)

/-- All bounded below complexes of associated sheaves, in the derived
category over the local ring. -/
theorem localSupportComplex (K : CochainComplex.Plus (ModuleCat.{0} R)) :
    Nonempty ((point p).mapDerivedCategory.obj
      (Transfer.run (supported (apart J)) ((tilde.functor R).mapCochainComplexPlus.obj K)) ≅
      Transfer.run (torsion (atIdeal J p))
        (((tilde.functor R) ⋙ point p).mapCochainComplexPlus.obj K)) :=
  Transfer.total (tilde.functor R) (point p) (supported (apart J)) (torsion (atIdeal J p))
    (flasque_resolutions (apart J)) (fun M _ => tilde_flasque M)
    (fun I => injective_fiber p I) (supportedNat J p) K

/-- The derived isomorphism of Remark 4.6 on a module, before taking
cohomology. Both sides are bounded below right derived functors. -/
theorem localSupportModule (M : ModuleCat.{0} R) :
    Nonempty ((point p).mapDerivedCategory.obj (onSingle (supported (apart J)) (tilde M)) ≅
      onSingle (torsion (atIdeal J p)) ((point p).obj (tilde M))) :=
  Transfer.single (tilde.functor R) (point p) (supported (apart J)) (torsion (atIdeal J p))
    (flasque_resolutions (apart J)) (fun M _ => tilde_flasque M)
    (fun I => injective_fiber p I) (supportedNat J p) M

/-- The actual stalk is isomorphic, as a module over the local ring, to the
right derived functor of ideal-power torsion on the stalk. -/
theorem localSupportStalk (M : ModuleCat.{0} R) (d : ℕ) :
    Nonempty ((point p).obj (((supported (apart J)).rightDerived d).obj (tilde M)) ≅
      ((torsion (atIdeal J p)).rightDerived d).obj ((point p).obj (tilde M))) :=
  Transfer.degree (tilde.functor R) (point p) (supported (apart J)) (torsion (atIdeal J p))
    (flasque_resolutions (apart J)) (fun M _ => tilde_flasque M)
    (fun I => injective_fiber p I) (supportedNat J p) M d

end IsoComm.V23.Support
