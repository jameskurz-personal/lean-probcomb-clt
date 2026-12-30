module

public import ProbCombCLT.Parameters.PowerOfTwo
public import ProbCombCLT.Parameters.BinaryLogarithms
public import ProbCombCLT.Parameters.GrowthScale
public import ProbCombCLT.Analysis.TensorPowerTrick
public import ProbCombCLT.Analysis.SumBounds
public import ProbCombCLT.Combinatorics.CardBound
public import ProbCombCLT.Combinatorics.MethodOfTypes
public import ProbCombCLT.Discrete.Balanced
public import ProbCombCLT.Discrete.SampleSpace
public import ProbCombCLT.Discrete.Independent
public import ProbCombCLT.Discrete.FinsetEntropy
public import ProbCombCLT.Discrete.Entropy
public import ProbCombCLT.Discrete.FibreResampling
public import ProbCombCLT.CLT.FejerKernel
public import ProbCombCLT.CLT.GaoWormaldCLT
public import ProbCombCLT.CLT.GaussianTransfer

/-!
# `ProbCombCLT`: Reusable Lean 4.37.0 Foundation for Probabilistic Combinatorics & CLTs

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Exports 16 zero-`sorry`, Palomar-ready (`module`-header) Lean 4.37.0 modules spanning:
- Nonlinear parameter-chain & growth-scale automation (`PowerOfTwo`, `BinaryLogarithms`, `GrowthScale`)
- Analytic amplification & counting tools (`TensorPowerTrick`, `SumBounds`, `CardBound`, `MethodOfTypes`)
- Measure-free finite/discrete probability, Shannon entropy & fibre resampling (`Balanced`,
  `SampleSpace`, `Independent`, `FinsetEntropy`, `Entropy`, `FibreResampling`)
- Esseen Fejér smoothing, Gao–Wormald factorial-moment CLT algebra, and exact Gaussian CDF /
  quantile / fixed-mass interval-width / Slutsky transfer (`FejerKernel`, `GaoWormaldCLT`,
  `GaussianTransfer`).
-/
