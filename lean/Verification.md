# Formal proof guide

## Verified statements

The companion manuscript states the weak-existence theorem for prescribed scalar and factor solutions, under (A1) and (A2), with the prescribed marginal laws, factor--driver joint path law and correlation. The formal target `LSV.Statement.Theorem1_1` quantifies over these inputs; `LSV.Statement.theorem1_1` proves it. The proof takes no additional martingale, compactness, or stochastic representation assumptions. `LSV.Statement.corollary_1_2` proves the positive continuous variance corollary. `LSV.Statement.paper_form` uses ordinary local Itô equations, a Borel positive weight on the active set itself, and the projected variance measure identity. Its output integral equations hold on a common full-measure event for all times through maturity; the auxiliary Wiener continuation supplies no information on the original interval.

Both proofs use Bernstein polynomials to assign probabilities to the nodes of a uniform grid. They couple martingale increments and pass to a joint limit. To identify the limiting size-biased law, both proofs partition the positive half-line into intervals whose endpoints form a geometric progression. Some intermediate arguments differ.

## Proof map

1. **Inputs and normalization (§§1–2).** `LSV/Statement.lean` fixes
   (i) jointly Borel finite-valued data, (ii) each prescribed solution
   with its own filtration, and (iii) the output `Coupling`.
   `Lane_Flux/ScaleConclusion.lean` gives the equivalence with the
   statement on [0,1], including the joint input law, conditional law and
   martingale equivalence. `Lane_Flux/ReferenceFP.lean` derives the
   transformed evolution from the reference equation.
2. **Product inequality and preservation of size bias (§§3–4).** `Lane_Product/Comparison.lean`
   proves the upper bound needed for existence. `Lane_Product/ActualPair.lean`
   obtains the limiting kernels and the product inequality along a common
   subsequence. `Lane_Rigidity/BandRigidity.lean` uses the
   partition into intervals described above.
   `MeanLimit.lean` disintegrates and normalizes the limiting law.
3. **Finite-state approximation (§5).** `Lane_Flux/CellRoot.lean`
   and `GridConv.lean` identify the reference flux using L² duality
   and a density argument for the full sequence. `LSV/GridAssemble.lean` and
   `LSV/GridSolver.lean` solve the equations for the joint probabilities
   of nodes and labels on successive time intervals.
4. **Construction of the chain (§6).** The proof processes the marked Poisson
   points in chronological order. It derives the compensation identity for
   integrands determined by the past just before each jump, the forward
   equations and the two martingale identities on each interval. An independent
   Brownian motion evaluated at the complementary time change supplies the
   Gaussian increment when the rate of quadratic variation is small. `LSV/GridInduction.lean` identifies the actual
   initial and evolving masses. `LSV/SegmentDelayed.lean` keeps future
   marks and the unrevealed count out of the filtration.
5. **Pasting and compactness (§§6–7).** `LSV/SegmentPortionMart.lean`
   transfers the martingale identities on each interval to that filtration and
   `LSV/SegmentSuccessive.lean` proves the cross terms without assuming
   independence between successive increments. `LSV/GridPaste.lean`
   combines the intervals. The càdlàg paths and time change identities in
   `Lane_Rigidity/CloudClock.lean` and the predictable rates in
   `Lane_RateUI/PlanRates.lean` give `LSV/GridMartingales.lean`.
   `Lane_RateUI/Extraction.lean` implements tightness, the continuous
   joint limit, and preservation of the Brownian property in the
   limiting filtration by delaying observations in the approximations. The right-limit argument uses projection of terminal
   events. There is no Skorokhod representation assumption.
6. **Identification (§8).** `Lane_Rigidity/PairApprox.lean` supplies
   common approximants. `Lane_Identification/PlannedFine.lean` and
   `GridToSquare.lean` use convergence of mixed moments to
   identify the stochastic integral on the limiting probability space. `Lane_Identification/Assembly.lean`
   establishes the SDE for the transformed log-price, excludes both endpoints,
   inverts the transformation and recovers the prescribed factor law.
   `Lane_Flux/RealizedAssembly.lean` identifies the occupation measure and
   the time change. `Lane_Flux/PlanClosure.lean` applies these results to
   a single sequence of couplings.
   `LSV/MainTheorem.lean` proves the final two martingale assertions.
   
The formalization establishes the main theorem and Corollary 1.2. The proof uses the one-sided bound required for the construction. The full density identity of Theorem 3.1, the Heston corollary and other supplementary results are outside the scope of the formalization.

## Verification results

The build completed all 8,594 jobs without warnings. All six checks passed.
The 3,316 declarations in `Audit.lean` use only subsets of `propext`,
`Classical.choice` and `Quot.sound`. The main theorem and its corollary
use all three. The main dependency walk visits 4,562 local declarations
including generated auxiliaries. Both dependency walks verify the expected
proof steps and check for excluded routes.

Run `bash verify.sh` to regenerate the logs. Optional kernel replays are
separate from these checks.

The compiler is the official Lean 4.36.0 release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The mathlib revision and transitive package dependencies are pinned in `lakefile.toml` and `lake-manifest.json`. The 202 vendored PaperLib and TauCeti Lean files are unchanged. See the README for upstream commits, licenses and the build commands.
