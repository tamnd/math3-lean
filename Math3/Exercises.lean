/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A1.Ch08Eigenvalues
import Math3.Exercises.A1.Ch09MarkovGraphsOdes
import Math3.Exercises.A1.Ch10Orthogonality
import Math3.Exercises.A1.Ch11LeastSquares
import Math3.Exercises.A1.Ch12Symmetric
import Math3.Exercises.A1.Ch13Svd
import Math3.Exercises.A1.Ch14DataPca
import Math3.Exercises.A2.Ch01VectorSpaces
import Math3.Exercises.A2.Ch02Quotients
import Math3.Exercises.A2.Ch03Duality
import Math3.Exercises.A2.Ch04Invariant
import Math3.Exercises.A2.Ch05Polynomials
import Math3.Exercises.A2.Ch06Jordan
import Math3.Exercises.A2.Ch07Rational
import Math3.Exercises.A2.Ch08Complex
import Math3.Exercises.A2.Ch09Spectral
import Math3.Exercises.A2.Ch10Forms
import Math3.Exercises.A2.Ch11Tensor
import Math3.Exercises.A2.Ch12Exterior
import Math3.Exercises.A3.Ch01Symmetries
import Math3.Exercises.A3.Ch02SubgroupsCosets
import Math3.Exercises.A3.Ch03HomomorphismsQuotients
import Math3.Exercises.A3.Ch04GroupActions
import Math3.Exercises.A3.Ch05Sylow
import Math3.Exercises.A3.Ch06SymmetricAlternating
import Math3.Exercises.A3.Ch07Products
import Math3.Exercises.A3.Ch08AbelianGroups
import Math3.Exercises.A3.Ch09CompositionSeries
import Math3.Exercises.A3.Ch10SolvableNilpotent
import Math3.Exercises.A3.Ch11FreeGroups
import Math3.Exercises.A3.Ch12SmallGroups
import Math3.Exercises.D1.Ch01Counting
import Math3.Exercises.D1.Ch02PermutationsCombinations
import Math3.Exercises.D1.Ch03Binomial
import Math3.Exercises.D1.Ch04Pigeonhole
import Math3.Exercises.D1.Ch05InclusionExclusion
import Math3.Exercises.D1.Ch06RecurrenceRelations
import Math3.Exercises.D1.Ch07GeneratingFunctions
import Math3.Exercises.D1.Ch08PartitionsStirling
import Math3.Exercises.D1.Ch13ColoringsPlanar
import Math3.Exercises.D1.Ch14Ramsey
import Math3.Exercises.D1.Ch15Probability
import Math3.Exercises.D1.Ch16Asymptotics
import Math3.Exercises.D11.Ch01Attack
import Math3.Exercises.D11.Ch02Invariants
import Math3.Exercises.D11.Ch03Monovariants
import Math3.Exercises.D11.Ch04Extremal
import Math3.Exercises.F1.Ch01Statements
import Math3.Exercises.F1.Ch02Quantifiers
import Math3.Exercises.F1.Ch03Proofs
import Math3.Exercises.F1.Ch04Sets
import Math3.Exercises.F1.Ch05Functions
import Math3.Exercises.F1.Ch06Relations
import Math3.Exercises.F1.Ch07Induction
import Math3.Exercises.F1.Ch08Integers
import Math3.Exercises.F1.Ch09PrimesCongruences
import Math3.Exercises.F1.Ch10Cardinality
import Math3.Exercises.F1.Ch11NToQ
import Math3.Exercises.F3.Ch11SetsInLean
import Math3.Exercises.F4.Ch01LeanAndTheEditor
import Math3.Exercises.F4.Ch02TermsAndTypes
import Math3.Exercises.F4.Ch03TacticAndTermProofs
import Math3.Exercises.F4.Ch04StructuresAndClasses
import Math3.Exercises.F4.Ch05MathlibLayout
import Math3.Exercises.F4.Ch06LemmaSearch
import Math3.Exercises.F4.Ch07Automation
import Math3.Exercises.F4.Ch08SetsFunctionsQuotients
import Math3.Exercises.F4.Ch09FormalizingLinearMaps
import Math3.Exercises.F4.Ch10LargeProjects
import Math3.Exercises.F4.Ch11Math3Lean
import Math3.Exercises.P1.Ch01ProbabilitySpaces
import Math3.Exercises.P1.Ch02ConditionalProbability
import Math3.Exercises.P1.Ch03RandomVariables
import Math3.Exercises.P1.Ch04Expectation
import Math3.Exercises.P1.Ch05DiscreteDistributions
import Math3.Exercises.P1.Ch06ContinuousDistributions
import Math3.Exercises.P1.Ch07JointDistributions
import Math3.Exercises.P1.Ch08ConditionalExpectation
import Math3.Exercises.P1.Ch09GeneratingFunctions
import Math3.Exercises.P1.Ch10LawsOfLargeNumbers
import Math3.Exercises.P1.Ch11CentralLimitTheorem
import Math3.Exercises.P1.Ch12MarkovChains
import Math3.Exercises.P1.Ch13Simulation
import Math3.Exercises.N2.Ch01Rn
import Math3.Exercises.N2.Ch02OpenSets
import Math3.Exercises.N2.Ch03Curves
import Math3.Exercises.N2.Ch04TotalDerivative
import Math3.Exercises.N2.Ch10MultipleIntegrals
import Math3.Exercises.N2.Ch11ChangeOfVariables
import Math3.Exercises.N2.Ch12LineIntegrals
import Math3.Exercises.N2.Ch13Green
import Math3.Exercises.N2.Ch09Lagrange
import Math3.Exercises.N2.Ch14Surfaces
import Math3.Exercises.N2.Ch15StokesGauss
import Math3.Exercises.N2.Ch16DifferentialForms
import Math3.Exercises.N3.Ch01MetricSpaces
import Math3.Exercises.N3.Ch02OpenClosed
import Math3.Exercises.N3.Ch03CompleteSpaces
import Math3.Exercises.N3.Ch04Compactness
import Math3.Exercises.N3.Ch05ContinuousMaps
import Math3.Exercises.N3.Ch06Connectedness
import Math3.Exercises.N3.Ch07NormedSpaces
import Math3.Exercises.N3.Ch08Contractions
import Math3.Exercises.N3.Ch09Baire
import Math3.Exercises.N3.Ch10ArzelaAscoli
import Math3.Exercises.N3.Ch11BanachDerivatives
import Math3.Exercises.N3.Ch12BoundedVariation
import Math3.Exercises.N3.Ch13Lebesgue
import Math3.Exercises.N3.Ch14StoneWeierstrass
import Math3.Exercises.N4.Ch01FirstOrder
import Math3.Exercises.N4.Ch02LinearSystems
import Math3.Exercises.N4.Ch03ExistenceUniqueness
import Math3.Exercises.N4.Ch04Dependence

/-!
# Exercises

The root of the library `Exercises`: the Lean form of the exercises of the book, with a stub
that holds `sorry` next to each one. This is the only library where `sorry` is allowed. No main
library imports it; `Solutions` imports it to prove the exercise statements.
-/
