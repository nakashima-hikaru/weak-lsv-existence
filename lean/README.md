# Weak existence for unregularized local–stochastic volatility models under measurable coefficients

Lean 4 formalization accompanying the paper of the same title. The main weak-existence theorem and the positive continuous variance corollary are proved in Lean.

## Main declarations

- [`LSV.Statement.Theorem1_1`](LSV/Statement.lean): formal target.
- [`LSV.Statement.theorem1_1`](LSV/MainTheorem.lean): proof of Theorem 1.1, without additional proof inputs.
- [`LSV.Statement.corollary_1_2`](LSV/ContinuousCorollary.lean): Corollary 1.2.
- [`LSV.Statement.paper_form`](LSV/OriginalForm.lean): local Itô formulation with the weight defined on the active set and the projected variance measure identity.
- [`LSV.Young.kernel_rigidity_4_1_geometric`](Lane_Rigidity/BandRigidity.lean): preservation of size bias in the limit (Theorem 4.1).

The target of the main theorem unfolds to:

```lean
∀ (d r : ℕ) (D : Data d r) (M : Market D) (N : Factor D),
  A1 M N → A2 M N → Nonempty (Coupling M N)
```

See [Verification.md](Verification.md) for the proof map, verified scope and recorded results. The product argument formalizes the one-sided estimate needed for the existence proof, not all independent supplementary results in the paper.

## Module boundaries

The project uses Lean's module system. Import `LSV` for the complete library or
`LSV.MainTheorem` for the main theorem and its dependencies. The local libraries
use `public import` and `@[expose] public section` to preserve access to
definitions used in downstream proofs. They use the public APIs of PaperLib
and TauCeti.

The proof inspection scripts need additional access. `checks/Main.lean` uses
`import all LSV.MainTheorem` to print the proof term. The two dependency walks
load a separate environment including private theorem bodies, so that the walk
can follow intermediate proofs across module boundaries.

## Build and check

Install the Lean release in `lean-toolchain`. The manifest pins mathlib and its dependencies. The public mathlib cache can optionally be fetched with `lake exe cache get`.

```sh
lake build
lake env lean checks/Main.lean
lake env lean Audit.lean
lake env lean checks/MainDeps.lean
lake env lean checks/BandProofDeps.lean
lake env lean checks/Native.lean
lake env lean checks/OriginalInformation.lean
```

Run `bash verify.sh` with Python 3 installed to build the project and run all
six checks. The script writes the current run to `logs/`, rejects warnings,
and verifies that every declaration listed in `Audit.lean` uses only axioms
from `propext`, `Classical.choice` and `Quot.sound`.

## External source: PaperLib

The seven unmodified Lean files under `PaperLib/Probability/SkorokhodSpace`
come from [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/SkorokhodSpace),
commit `6fbdced1be1cb1154052f19f5ca64052e32dc819`, under the Apache license,
Version 2.0 (included as `PaperLib/LICENSE`). We use the bounded finite-range
stopping time criterion for tightness on real-valued càdlàg paths on [0,1].
The proof works directly with laws in the Skorokhod topology.

The unmodified [Carathéodory module](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/ODE/Caratheodory.lean)
is included under the same license and commit. In §5 we use its
forward solution, absolute continuity, a.e. derivative and uniqueness
for a vector field with a time-integrable Lipschitz bound. No open
challenge or unproved external existence statement is used.


## External source: Tau Ceti

The unmodified files under `TauCeti/` are from
[TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0),
tag `v4.36.0`, commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`,
released under the Apache license, Version 2.0
(`TauCeti/LICENSE`). We also use Tau Ceti's Doob L² maximal inequality for the deterministic grids in Lemma 6.1, together with its martingale composition and finite-supremum lemmas. The selected quantile dependencies include the
pushforward identity on the open unit interval, which applies also when
the target law has atoms. They do not by themselves prove the martingale
normal approximation in §6. The additional files under MeasureTheory
and Topology are imported by PaperLib’s Carathéodory module.

The finite Poisson sampling argument uses the size-biased count identity
from [Tau Ceti Poisson SizeBias](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/Distributions/Poisson/SizeBias.lean).
The padded-sample deletion and strict-past compensator are proved here.

## Stochastic calculus

The same pinned Apache-2.0 repositories supply
[PaperLib's local stochastic integral](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StochasticCalculus/LocalIntegral),
[Itô's formula](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/StochasticCalculus/ItoFormula/ItoProcess.lean),
the independent Wiener continuation and [Tau Ceti's filtered Brownian motion](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Probability/BrownianMotion/Filtered.lean),
together with their transitive imports. The local applications explicitly
bridge the finite interval and local-integral conventions. The upstream
results are not themselves existence theorems for the coupled equation.
All vendored files remain byte-for-byte unchanged.

## Optional kernel replay

```sh
lake env leanchecker --verbose LSV.MainTheorem
lake env leanchecker --verbose LSV.GridMartingales
lake env leanchecker --verbose LSV.ContinuousCorollary
lake env leanchecker --verbose Lane_Flux.PlanClosure
```

These are additional checks against the compiled imports, not an independent foundational verifier or a replay of all of mathlib. On constrained machines, limiting parallel jobs with `LEAN_NUM_THREADS=1` is recommended.
