# Distributed beamforming and minimum spacing

These are Lean 4 proofs for a minimum-error array design problem. They prove the finite-array interval, the fixed-layout height formula and the two-sided fixed-height rate for the expected loss. **The general spacing theorem is still conditional.** The proof map below identifies its open steps.

## Reproduce the checks

Use Elan with the toolchain in `lean-toolchain`. The project pins Lean 4.30.0-rc2 and Mathlib commit `5450b53e5ddc75d46418fabb605edbf36bd0beb6`. With Git and Elan available, run

```sh
git clone https://github.com/jeming7/beamforming-lean.git
cd beamforming-lean
lake exe cache get
lake build
lake env lean Beamforming.lean
lake env lean ProofAudit.lean
```

The first cache download can be large. The last two commands print the axiom dependencies of the principal results and a wider list of 251 named theorems and lemmas, respectively. A normal build checks the local declarations with the Lean kernel. The expected foundations are propositional extensionality, classical choice and quotient soundness. The presence of a theorem hypothesis is separate from its axiom audit. Inspect the signatures and definitions to see what remains assumed.

## Model and proof map

**Model.** The code uses the exponent 2 in the squared Hilbert norm throughout. `Noise.lean` derives the expected integrated error under a probability law on directions, a square-integrable target, scalar unit-modulus responses, independent complex errors at each direction, common moments and measurability. It does not assume independence between directions. `Field.lean` defines the coherent field and regularized objective, derives the dual estimate by completing a square, and takes the infimum over all feasible layouts and complex weights. In [Bridge](Bridge.lean), `BeamNoise.expected_cost` and `BeamNoise.expected_optimum` identify this objective and its infimum with those of the random field in complex L², for both discrete and continuous observations.

### Theorem 1. Spacing and limiting shape

| Module | What Lean checks |
| --- | --- |
| [Profile](Profile.lean) | Bounds on the two angular profiles, factor two, the exact one-sided constant, Hölder minimization, positive bounded clipping, and the radial infimum for measurable profiles. |
| [DualProfile](DualProfile.lean) | Explicit measurable dual test, paired angular moment, and normalization of the lower coefficient. Equal magnitudes split the test equally between the two directions. |
| [Rigidity](Rigidity.lean) | A density constrained by a pointwise cap maximizes the weighted integral by filling a strict superlevel set. A positive threshold and a null level set give uniqueness. The proof includes missing mass and the passage from vague to weak convergence at unit mass. |
| [Packing](Packing.lean) | Periodic repetition preserves Euclidean spacing. A periodic density bound implies the cube count, the limiting density cap, nonnegativity and a mass bound. The product sup metric specifies cubes, while spacing uses the Euclidean sum of squares. |
| [Saturation](Saturation.lean) | A fixed-layout dual estimate passes to the limit along a subsequence. The resulting inequality forces saturation of the limiting test-power integral at the optimum under the approximation and normalization hypotheses. |
| [Kernel](Kernel.lean) | Localization with a fractional difference integral. Under the row, decay and row-mass hypotheses the integrated squared error times the scale tends to zero. |
| [Layers](Layers.lean) | Exact reconstruction from the line multipliers and the limit of the weighted sum of mask contributions under the stated window and mask limits. |
| [Limits](Limits.lean), [SharpInterval](SharpInterval.lean) | The test and design estimates imply the bounds on the scaled infima, their ratio and the limiting one-sided value. A separate eventual lower estimate avoids requiring boundedness of a sequence of real infima. |

**Inputs still required for the physical spacing theorem.** In `Beamforming.Asymptotic.sharp_interval`, `PowerApproximation` requires approximants to each angular test with limits of the pairings and the appropriate uniform-in-layout power bounds. `Construction` requires separated positions and weights with the stated scaled field residual and weight power for every radial value, to arbitrary accuracy. These are substantive hypotheses. The physical plane-wave estimates that supply them have not been formalized here. In particular the code does not prove stationary phase on the circle and sphere, the tangent-plane Fourier inversion for the actual kernel, the choice of rotations and smooth masks, the Poisson error bounds, the sharp lattice counts or the complete recovery sequence.

`Beamforming.Packing.rigidity_of_limits` uses a periodic packing density theorem, threshold data, and a further vague limit with integrable density reaching the stated test power along each subsequence. The stronger `Beamforming.Packing.shape_of_optimal` replaces the saturation hypothesis with convergence of the scaled fixed-layout error to a positive value, a normalization identity for the limiting test, and approximating tests with the specified collected-power estimates along the further subsequences (`ApproxOn`). The code derives saturation, the cap and weak convergence from these inputs. It does not prove the sharp planar and spatial sphere-packing theorems, the compactness and fixed-test estimates for the particular arrays, or the identification of the threshold data with the specific radial body from scratch. In particular a concrete target and the Hilbert representative must correspond, and the chosen spatial measure and parameters must be those of the physical model.

### Theorem 2. Height

* [Height](Height.lean) proves the graph minimum over actual acyclic orientations for a nonempty finite team. Each longest directed path exists. The minimum span is attained, the feasibility criterion is an equivalence, and equally spaced heights give a universal bound that is sharp for coincident positions.
* [Lift](Lift.lean) proves the phase identity, field and power invariance, surjectivity of rephasing, equality of all attainable layout errors, and the equivalence of the constrained horizontal and slab optimizations. For real-valued infima compare feasible problems. Lean gives an arbitrary default to the infimum of the empty set.
* [Angular](Angular.lean) uses the actual plane wave at a fixed elevation and an arbitrary Borel probability measure on azimuth in radians. `expected_slab_reduction` proves equality between the expected-error infimum over slab layouts and physical drives and the coherent planar infimum with the span constraint. For the rate the azimuth law is uniform and normalized.
* [Arc](Arc.lean) and [ArcDecay](ArcDecay.lean) supply a test with nonzero pairing and prove its power decay. [SlabPacking](SlabPacking.lean) and [Rate](Rate.lean) give a quadratic count and a lower bound uniform in the layout.
* [CircleEnergy](CircleEnergy.lean) through [CircleResidual](CircleResidual.lean) construct the planar field using a Fourier expansion on a square, a finite grid and a correction of the coefficients. [Thinning](Thinning.lean) through [ThinningRate](ThinningRate.lean) remove conflicts and complete the team to exactly the requested size.
* [HeightRate](HeightRate.lean) proves `Beamforming.Angular.expected_fixed_height_rate` directly for the expected integrated squared error of noisy plane waves. It combines both analytic estimates for every positive team size, any fixed finite nonnegative slab height, any positive spacing and wavenumber, and an elevation strictly between the poles. The measurable target is nonzero in L² and its circle H¹ᐟ² difference quotient is integrable on the product of the circles. The errors are measurable, independent across agents at each direction and have a common nonzero mean and a positive finite variance. The constants are uniform in the noise laws with those moments. No planar recovery or test decay hypothesis is left in this result.

### Theorem 3. Finite arrays

[Gauge](Gauge.lean) and [Finite](Finite.lean) prove the finite interval and its clipped version for the objective in [Field](Field.lean). The assumptions include a nonzero test, positive coherence, a feasible upper witness, a nonnegative even integrable gauge with positive mass and the packing property, and an integrable nonnegative majorant with a pointwise inequality throughout the allowed region. For clipping, local averages are finite, the approximation is pointwise, and the singleton packing condition gives a gauge at most one almost everywhere. The interval proof also works for a real threshold whenever the required inequality holds. There is no assumption of an optimal witness or a search grid. [Stochastic](Stochastic.lean) states both intervals directly for the expected integrated error of the physical drives. In `BeamNoise.stochastic_interval` and `BeamNoise.stochastic_clipped_interval`, the upper endpoint is the expected error of a specified feasible design and is proved equal to its coherent formula. Here the packing condition holds almost everywhere for every separated finite set, so the singleton bound is derived. The target, responses and random errors have the measurability and moment assumptions in the model above.

These results do not check the numerical tables, specific cone quadrature, physical dipole simulations or the correctness of a real antenna model.

## Scope

The public files contain formalizations and build information. No article, private data or simulation archive is needed. The proofs were developed with generative AI assistance. Human review of the correspondence between the formal definitions and the intended mathematics remains important.
