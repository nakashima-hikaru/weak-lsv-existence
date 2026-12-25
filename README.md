# Weak existence for unregularized local–stochastic volatility models under measurable coefficients

[![Lean verification](https://github.com/nakashima-hikaru/weak-lsv-existence/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/nakashima-hikaru/weak-lsv-existence/actions/workflows/lean.yml)

Hikaru Nakashima

Preprint (25 December 2026), with accompanying Lean 4 formalization.

## Abstract

We prove weak existence for unregularized local–stochastic volatility models with Borel coefficients. Given nonexplosive reference and autonomous finite-dimensional factor diffusions starting from deterministic points, we construct a solution preserving the reference price marginals and the joint path law of the factor and its Brownian driver. Positivity and weighted pathwise integrability of the factor variance suffice without assuming joint densities or a finite mean of that variance. The result allows degenerate and unbounded coefficients and perfect correlation, and covers Heston-type models without the Feller condition, even with zero initial variance.

## Manuscript and formalization

- [Version 1.0.0 (PDF and release)](https://github.com/nakashima-hikaru/weak-lsv-existence/releases/tag/v1.0.0)
- [Manuscript (PDF)](lsv_weak_existence.pdf)
- [LaTeX source](lsv_weak_existence.tex)
- [Lean formalization](lean/README.md)
- [Verification scope](lean/Verification.md)

## Citation

Nakashima, H. (2026). *Weak existence for unregularized local-stochastic volatility models under measurable coefficients*. Preprint, version 1.0.0. <https://github.com/nakashima-hikaru/weak-lsv-existence/releases/tag/v1.0.0>.

```bibtex
@unpublished{Nakashima2026WeakLSV,
  author = {Nakashima, Hikaru},
  title = {Weak existence for unregularized local-stochastic volatility models under measurable coefficients},
  year = {2026},
  note = {Preprint, version 1.0.0},
  url = {https://github.com/nakashima-hikaru/weak-lsv-existence/releases/tag/v1.0.0}
}
```

## Lean 4 verification

The Lean project pins its toolchain and dependencies. Install Lean using elan, then run:

```sh
cd lean
lake exe cache get
bash verify.sh
```

GitHub Actions runs `verify.sh` (build, six proof checks, and axiom audit). See the [formalization README](lean/README.md) for precise verified scope. The manuscript is a preprint, not a peer-reviewed publication.
