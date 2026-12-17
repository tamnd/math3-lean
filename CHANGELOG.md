# Changelog

All notable changes to math3-lean are in this file. The versions follow the milestones of the handbook.

## Unreleased

### Added

- P1 Chapter 13 in `Math3.P1`: pseudorandom generators and their period, RANDU, the inverse transform, the alias method and its correctness, the Monte Carlo estimator and its error, the chi-squared statistic and its mean, antithetic variables, the Metropolis algorithm and its stationary law, the Kolmogorov-Smirnov statistic that does not depend on the law, rejection sampling and its correctness, and the Box-Muller transform, with 21 ties, and the Lean exercises `exr:sim-lean`.

## v0.2.11 (2026-12-16)

### Added

- D1 Chapter 6 in `Math3.D1`: the towers of Hanoi with the least number of moves, the count of the regions cut by lines from its recurrence, the domino tilings and the Fibonacci numbers, linear recurrences with their solutions and their characteristic polynomial linked to Mathlib, the solution for distinct and for repeated roots, the inhomogeneous recurrences and their particular solutions, the golden ratio and the formula of Binet, the Fibonacci number as the nearest integer and the ratio of consecutive terms, the doubling formulas and the fast doubling algorithm, with 19 ties, and the Lean exercises `exr:rec-binet-lean`.
- P1 Chapter 12 in `Math3.P1`: transition matrices and Markov chains, the probability of a path and the restart at a time, the equation of Chapman and Kolmogorov, accessible and communicating states with their classes, irreducible chains and the period with the positive power of an aperiodic chain, hitting probabilities and first step analysis, recurrent and transient states with the criterion by the series of return probabilities, the mean number of returns, the theorem of Polya in dimensions one and two, stationary distributions with their existence and uniqueness, positive recurrence, total variation and coupling, the convergence theorem, the ergodic theorem for the expected time averages of an aperiodic chain, reversible chains and detailed balance, the gambler's ruin, and the simulation of a chain and power iteration, with 37 ties, and the Lean exercises `exr:markov-lean`.
- D1 Chapter 7 in `Math3.D1`: formal power series and ordinary generating functions, the product as a convolution and the formal derivative, the geometric series and its inverse with the negative powers of 1 - x, rational generating functions and the change of a sequence, recurrences solved by partial fractions, the Catalan numbers with their quadratic equation and closed formula, the count of Dyck paths and of triangulations, integer partitions with the product of Euler and the theorem that odd parts and distinct parts are equal in number, the partition numbers by a table, exponential generating functions with the binomial convolution, the product of exponentials and the surjections, with 22 ties, and the Lean exercises `exr:gf-catalan-lean`.
- D1 Chapter 8 in `Math3.D1`: set partitions and the Stirling numbers of the second kind with their recurrence, powers as sums of falling factorials, the Bell numbers with their recurrence and the Bell triangle, the cycle decomposition of a permutation and its uniqueness, the Stirling numbers of the first kind with their recurrence, the rising factorial and its expansion, the recurrence of the partitions of n into k parts, the conjugate partition, and balls in identical boxes, with 17 ties, and the Lean exercises `exr:ptn-lean`.

### Changed

- `bookexport` writes a shorter statement: the signature with the last part of the name only (the entry has the full name), broken into lines of at most 80 columns at the binders, printed inside the namespace of the declaration and with `MeasureTheory`, `ProbabilityTheory`, `Filter`, `Topology`, `Finset`, `Polynomial`, `Matrix`, `PowerSeries` and `Function` open. A statement that needs one of these namespaces starts with a line `open ...`. A statement whose type is a chain of `∧` puts each part on its own line, in parentheses when it needs them. The fixture has a new long statement, `prop:double-facts`. The long statements of P1 Chapter 11 had up to 911 characters on one line.

## v0.2.10 (2026-12-16)

### Added

- D1 Chapter 2 in `Math3.D1`: permutations and arrangements, the falling factorial, the number of injections and of permutations, the next permutation in lexicographic order, combinations and their number, lattice paths, selections with repetition and stars and bars, multinomial coefficients with the count of words and of placements and the multinomial theorem, the division rule, and seatings at a round table, with 16 ties, and the Lean exercises `exr:sel-injections-lean`.
- D1 Chapter 3 in `Math3.D1`: binomial coefficients as the number of subsets, the row sums and the symmetry, the hockey stick and Vandermonde identities, the binomial theorem over a commutative semiring, partial alternating sums and the moments of a row, the central binomial coefficient with its bounds and the unimodal rows, lattice paths with the reflection principle and the ballot theorem, the rows of Pascal's triangle modulo a prime and modulo 2 with the number of odd entries, and the theorem of Lucas, with 19 ties, and the Lean exercises `exr:bin-lean`.
- D1 Chapter 4 in `Math3.D1`: the pigeonhole principle and its general form with the ceiling, the average and the block sums, the pair of numbers where one divides the other, the approximation theorem of Dirichlet and the infinitely many good fractions, the theorem of Erdős and Szekeres with the proof of Seidenberg and the monotone subsequence of length at least the square root, patience sorting as a program with the proof that it finds a longest increasing sublist, and the infinite pigeonhole principle with the constant and the monotone subsequences, with 15 ties, and the Lean exercises `exr:pig-lean`.
- D1 Chapter 5 in `Math3.D1`: inclusion and exclusion for two and three sets and in general, with the symmetric form, derangements with their number, their recurrence and the nearest integer to `n!/e`, the number of surjections with its identities and the formula for the Stirling numbers of the second kind, the totient formula and the sieve that computes it, the partial alternating sums of binomial coefficients and the inequalities of Bonferroni, with 16 ties, and the Lean exercises `exr:ie-totient-lean`.

### Fixed

- D1 Chapter 1: `cnt_product_rule` (`thm:product-rule`) now asks that the set `S` of lists is nonempty, as the handbook does after tamnd/math3-handbook#1373, and its hypothesis asks for the count only at the lists `p` that begin a list of `S`, as the book says. The old statement made the empty list a beginning at the first step even when `S` is empty, a hypothesis that the book did not state.

## v0.2.9 (2026-12-16)

### Added

- P1 Chapter 9 in `Math3.P1`: the probability generating function with its limit at one, its properties and the moments it gives, the generating function of a sum of independent variables and of a random sum, branching processes with the generating function of each generation, the extinction probability as the least fixed point and a simulation of the process, the moment generating function with the normal case, the exchange of a series of nonnegative variables and the expectation, the moments from the series of the moment generating function, the moment generating function of a sum of independent variables, and the uniqueness theorem, with 17 ties, and the Lean exercises `exr:gf-lean-mgf-normal`.
- P1 Chapter 10 in `Math3.P1`: convergence in probability, almost sure convergence and convergence in distribution with their links to the Mathlib notions, the implications between them, the weak law of large numbers with the bound of Chebyshev, the Chernoff bound, the lemma and the inequality of Hoeffding, the strong law of large numbers from Mathlib and its proof under a fourth moment, the law of frequencies, the Monte Carlo method, and the Bernstein polynomials, with 15 ties, and the Lean exercises `exr:lln-lean-strong-law`.
- P1 Chapter 11 in `Math3.P1`: the standardized sum and its affine invariance, the theorem of Polya on distribution functions, the exponential limit and the continuity theorem for moment generating functions, the central limit theorem with a proof through moment generating functions, the theorem of de Moivre and Laplace in its local and its integral form, the normal approximation of the binomial law, the Galton board, asymptotic confidence intervals, and the uniform convergence of the distribution functions under a third moment as a weaker form of the theorem of Berry and Esseen, with 12 ties, and the Lean exercises `exr:clt-lean`.
- D1 Chapter 1 in `Math3.D1`, the first chapter of D1: finite sets and their size, the sum rule and the complement, the product rule for pairs and for lists built step by step, words and the number of functions and of subsets, the enumeration of subsets and of words with proofs that each object comes once, the bijection between even and odd subsets, double counting, the handshake count and the odd vertices, with 14 ties, and the Lean exercises `exr:cnt-product-rule-lean`.

## v0.2.8 (2026-12-16)

### Added

- P1 Chapter 5 in `Math3.P1`: the Bernoulli, binomial, geometric, negative binomial, hypergeometric and Poisson laws with their means and variances, the shape of the binomial probabilities, the lack of memory of the geometric law, the negative binomial law as a sum of waits, the limits from the hypergeometric law to the binomial law and from the binomial law to the Poisson law, and the slot model of rare events, with 17 ties, and the Lean exercises `exr:dl-lean-poisson-limit`.
- P1 Chapter 6 in `Math3.P1`: the uniform, exponential, normal, gamma, beta, chi squared and Cauchy laws with their densities and their link to the Mathlib measures, the moments of these laws, the geometric limit, the lack of memory and the minimum of exponential variables, the normal density and affine maps of normal variables, the standard normal distribution function, the beta function, and the tangent of a uniform angle, with 20 ties, and the Lean exercises `exr:cl-lean-normal-integrates`.
- P1 Chapter 7 in `Math3.P1`: random vectors and joint distribution functions, joint mass functions and joint densities with their marginals, the expectation of a function of two variables, independent random variables and the criteria for independence, convolutions and the laws of sums, sums of Poisson variables, the expectation of a product, covariance, the variance of a sum, correlation and the inequality of Cauchy and Schwarz, the change of variables in the plane, and the bivariate normal law, with 30 ties, and the Lean exercises `exr:jd-lean-covariance`.
- P1 Chapter 8 in `Math3.P1`: conditional mass functions and densities, the conditional expectation given a value and given a random variable with its link to the Mathlib conditional expectation, the tower rule, taking out what is known, conditioning on an independent variable, the conditional variance and the conditional variance formula, the best predictor in mean square, the general conditional expectation with its existence and uniqueness, and Wald's identity, with 16 ties, and the Lean exercises `exr:ce-lean-tower`.

## v0.2.7 (2026-12-15)

### Added

- N1 Chapter 17 in `Math3.N1`: first order equations and initial value problems, the equation y' = ky, separation of variables, linear equations of first order, the equation y'' + y = 0, the Lipschitz condition and the integral equation, the theorem of Picard and Lindelöf, Grönwall's inequality, and the methods of Euler and Heun with the error bound of Euler's method, with 14 ties.
- P1 Chapter 1 in `Math3.P1`: sample spaces, σ-algebras and the σ-algebra generated by a family, events, the axioms of Kolmogorov and their link to Mathlib's probability measures, the rules of probability, the union bound and the continuity of probability, finite and discrete probability spaces, the uniform probability on [0, 1], Buffon's needle by simulation, and Vitali sets with the theorem that no fair probability is defined on all subsets, with 19 ties, and the Lean exercises `exr:ps-lean-union-bound`.
- P1 Chapter 2 in `Math3.P1`: conditional probability and the conditioned probability measure, the multiplication rule, the law of total probability, Bayes's rule, independent, mutually and pairwise independent events with their complements, the coin tossing measure, the limit superior of events and the two lemmas of Borel and Cantelli, with 14 ties, and the Lean exercises `exr:cp-bayes-lean`.
- P1 Chapter 3 in `Math3.P1`: measurable functions and random variables with the half-line test, sums, multiples, maxima and minima, the distribution as an image measure and the canonical model, distribution functions with their four properties and the fact that they determine the distribution, discrete random variables and mass functions, densities and the density of a monotone function of a random variable, and quantile functions with the switching rule, the median and the quantile transform, with 21 ties, and the Lean exercises `exr:rv-lean-cdf-limits`.
- P1 Chapter 4 in `Math3.P1`: the expectation of discrete random variables and of random variables with a density, the general expectation as a limit over grids and its link to the Mathlib integral, the law of the unconscious statistician, linearity, the variance, the standard deviation and the moments, the inequalities of Markov, Chebyshev and Jensen with the supporting line of a convex function, zero variance, and the tail formula, with 17 ties, and the Lean exercises `exr:exp-lean-chebyshev`.

## v0.2.6 (2026-12-15)

### Added

- N1 Chapter 12 in `Math3.N1`: a table of antiderivatives, partial fractions and the antiderivatives of rational functions, improper integrals with the comparison test and absolute convergence, the integral test and Euler's constant, the Gaussian integral, the gamma function, Wallis's product and Stirling's formula, with 15 ties.
- N1 Chapter 13 in `Math3.N1`: floating point numbers and rounding, bisection and the order of convergence, contractions and fixed point iteration, Newton's method and its quadratic convergence, the trapezoidal rule and Simpson's rule with their error bounds, and Richardson extrapolation and Romberg's method, with 24 ties.
- N1 Chapter 14 in `Math3.N1`: pointwise and uniform convergence, the uniform norm and the uniform Cauchy criterion, uniform limits of continuous functions, Dini's theorem, integrals and derivatives of limits, series of functions and the Weierstrass M-test, the Takagi function that has no derivative, and Bernstein polynomials with the Weierstrass approximation theorem, with 23 ties.
- N1 Chapter 15 in `Math3.N1`: power series and the radius of convergence, the ratio test and the Cauchy-Hadamard formula, uniform convergence on smaller intervals, term by term differentiation and integration, Taylor series and analytic functions, the binomial series, Abel's theorem, Machin's formula for pi and products of power series, with 22 ties.
- N1 Chapter 16 in `Math3.N1`: the exponential function from its series, the logarithm and real powers, the growth of exp and log, sine and cosine from their series, the number pi, tangent and arctangent with the Leibniz series, the hyperbolic functions, and the irrationality of e and pi, with 35 ties.

## v0.2.5 (2026-12-15)

### Added

- N1 Chapter 7 in `Math3.N1`: the derivative at a point, the best linear approximation, differentiable functions are continuous, the rules of differentiation, the derivative of an inverse function and higher derivatives, with 13 ties.
- N1 Chapter 8 in `Math3.N1`: local extrema and Fermat's rule, Rolle's theorem, the mean value theorem, what the derivative says about the function, Darboux's theorem that derivatives cannot jump, L'Hôpital's rule and convex functions, with 19 ties.
- N1 Chapter 9 in `Math3.N1`: Taylor polynomials, the remainder and its error bounds, extrema and the order of contact, little o and the Peano remainder, and functions whose remainder does not vanish, with 12 ties.
- N1 Chapter 10 in `Math3.N1`: partitions with lower and upper sums, the integral and Riemann's criterion, the integrability of monotone and continuous functions, the properties of the integral, the mean value theorem for integrals, Riemann sums and a function without an integral, with 24 ties.
- N1 Chapter 11 in `Math3.N1`: the integral as a function of its upper end, the two forms of the fundamental theorem, antiderivatives, integration by parts, substitution and the logarithm as an integral, with 12 ties.

## v0.2.4 (2026-12-15)

### Fixed

- F1 Chapter 7: the theorem `indFactorial_eq_indProd` no longer carries the tie `def:factorial`, which is a definition. The definition `indFactorial` keeps the tie, so the chapter still ties 27 labels, with one declaration fewer. The handbook check L002 reported the theorem as a fault.

## v0.2.3 (2026-12-15)

### Added

- F1 Chapter 7 in `Math3.F1`: the natural numbers, the principle of induction and induction from any start, the sums of Gauss and of a geometric series, Bernoulli's inequality, tilings by L-trominoes, strong induction and products of primes, least elements and the well-ordering principle, definitions by recursion with sums, products, factorials and the Fibonacci numbers, the binomial coefficients and the binomial theorem, with 27 ties, and the Lean exercises `exr:ind-lean-even-sum` and `exr:ind-lean-geometric`.
- F1 Chapter 8 in `Math3.F1`: the rules of the integers and of their order, divisibility, the division algorithm, the greatest common divisor with the Euclidean algorithm and its speed, Bezout's identity and the extended Euclidean algorithm, linear equations in integers, coprime integers, the least common multiple, and representations in a base with their uniqueness, with 27 ties, and the Lean exercises `exr:div-lean-division` and `exr:div-lean-gcd`.
- F1 Chapter 9 in `Math3.F1`: primes and trial division, Euclid's lemma, the infinitude of primes and gaps between primes, the fundamental theorem of arithmetic and the count of divisors, congruences and residue classes, inverses modulo n and cancellation, the theorems of Fermat and Euler with the totient, the Chinese remainder theorem, the sieve, fast modular powers and the correctness of RSA, with 24 ties, and the Lean exercises `exr:pc-lean-euclid` and `exr:pc-lean-congr`.
- F1 Chapter 10 in `Math3.F1`: equinumerous sets, finite sets with the pigeonhole principle and the well-defined size, countable sets, the pairing function, the countability of the rationals with the Calkin-Wilf tree, products, unions and finite sequences of countable sets, uncountable sets, Cantor's diagonal argument and his power set theorem, and the Schroeder-Bernstein theorem, with 30 ties, and the Lean exercises `exr:card-lean-pigeonhole`, `exr:card-lean-cantor` and `exr:card-lean-odd`.
- F1 Chapter 11 in `Math3.F1`: Peano systems and the recursion theorem, addition, multiplication and order of the natural numbers from the axioms, the integers from pairs with their rules, the rationals from pairs with their field operations, lowest terms, repeating decimals and the gaps in the rationals, with 16 ties, and the Lean exercises `exr:nq-lean-add-assoc`, `exr:nq-lean-succ-mul` and `exr:nq-lean-add-cancel`.

## v0.2.2 (2026-12-15)

### Added

- N1 Chapter 1 in `Math3.N1`: the gap in the rationals, ordered fields with the rules of order and of the absolute value, bounds, supremum and infimum, completeness of `ℝ`, the Archimedean property, the integer part, the density of the rationals, `n`-th roots, intervals and nested intervals, the uncountability of `ℝ`, Dedekind cuts and the uniqueness of the complete ordered field, with 24 ties.
- A1 Chapter 12 in `Math3.A1`: symmetric matrices, real eigenvalues and orthogonal eigenvectors, the spectral theorem and the spectral sum, quadratic forms and principal axes, positive definite and semidefinite matrices with the five tests, the Cholesky factorization and the Rayleigh quotient, with 13 ties, and the Lean exercises `exr:sym-ata` and `exr:sym-sum-pd`.
- A1 Chapter 11 in `Math3.A1`: residuals and least squares solutions, the projection and the normal equations, `AᵀA` and the Gram determinant, regression lines and polynomial fits, least squares by QR, discrete Fourier fits and the sensitivity of least squares, with 17 ties, and the Lean exercises `exr:lsq-normal-proof` and `exr:lsq-ata-proof`.
- F1 Chapter 2 in `Math3.F1`: predicates and truth sets, the two quantifiers, their negations, the order of nested quantifiers and unique existence, with 7 ties, and the Lean exercises `exr:quant-lean-read` and `exr:quant-lean-push-neg`.
- F1 Chapter 5 in `Math3.F1`: functions and graphs, range, image and preimage with their laws, composition, injective, surjective and bijective maps, inverse and one-sided inverse functions, sequences and the count of functions, with 24 ties, and the Lean exercises `exr:fun-lean-surjective-comp` and `exr:fun-lean-left-inverse`.
- F1 Chapter 3 in `Math3.F1`: what a proof is, even and odd numbers, the parity of sums, products and squares, rational and irrational numbers, the irrationality of `√2` and the product of two consecutive integers, with 10 ties, and the Lean exercises `exr:pf-lean-change-line` and `exr:pf-lean-parity`.
- A1 Chapter 8 in `Math3.A1`: eigenvectors and eigenvalues, the characteristic polynomial with the trace and the determinant, eigenspaces, diagonalization and the independence of eigenvectors, algebraic and geometric multiplicities, complex eigenvalues and the real form, linear recurrences and the power method with the Rayleigh quotient, with 28 ties, and the Lean exercises `exr:eig-commuting` and `exr:eig-cayley-hamilton`.
- A1 Chapter 10 in `Math3.A1`: inner products and inner product spaces, the Cauchy-Schwarz inequality and Pythagoras, orthogonal and orthonormal sets with coordinates and Parseval, orthogonal complements and the four fundamental subspaces, orthogonal projections, the projection matrix and best approximation, the Gram-Schmidt process, the QR factorization, orthogonal matrices and Householder reflections, with 30 ties, and the Lean exercises `exr:orth-complement-proof` and `exr:orth-group`.
- N1 Chapter 2 in `Math3.N1`: the limit of a sequence, convergent, divergent and bounded sequences, the uniqueness of limits, the algebra of limits, limits and inequalities, the squeeze theorem, the standard limits and sequences that tend to infinity, with 15 ties.
- N1 Chapter 3 in `Math3.N1`: monotone sequences and the monotone convergence theorem, Heron's iteration, Euler's number, subsequences and the Bolzano-Weierstrass theorem, Cauchy sequences and the Cauchy criterion, and the limit superior and limit inferior, with 21 ties.
- N1 Chapter 5 in `Math3.N1`: limits of functions, one-sided limits and limits at infinity, the sequential criterion, the algebra of limits and the squeeze theorem, continuity at a point and on a set, sums, products, quotients and compositions of continuous functions, jumps and removable discontinuities, monotone functions, and the functions of Dirichlet and Thomae, with 22 ties.
- N1 Chapter 6 in `Math3.N1`: the intermediate value theorem and its consequences, roots of polynomials of odd degree, fixed points, the extreme value theorem, uniform continuity and the Heine-Cantor theorem, strictly monotone functions and the continuity of the inverse function, with 16 ties.
- N1 Chapter 4 in `Math3.N1`: series and their partial sums, the geometric series, the linearity of sums and the tails of a series, terms that tend to zero and the harmonic series, the Cauchy criterion, series with nonnegative terms, the comparison and limit comparison tests, condensation and the p-series, the ratio and root tests, alternating series, absolute and conditional convergence, rearrangements and the Riemann rearrangement theorem, and the Cauchy product, with 25 ties.
- A1 Chapter 9 in `Math3.A1`: Markov matrices and probability vectors, the eigenvalue 1 and steady states, regular chains and the positive case of Perron, the rate of PageRank, the incidence matrix and the Laplacian of a graph with its quadratic form and its connected components, systems of linear differential equations with eigenvector solutions, the matrix exponential and its diagonal form, and stability with the trace and the determinant, with 22 ties, and the Lean exercises `exr:mk-stochastic-proof` and `exr:dyn-exp-sum`.
- A1 Chapter 13 in `Math3.A1`: singular values and singular vectors, the singular value decomposition with its existence and the rank, the spectral and Frobenius norms in terms of the singular values, the condition number, the pseudoinverse, the image of the unit circle as an ellipse, the Weyl inequality for singular values and the Eckart-Young theorem, with 14 ties, and the Lean exercises `exr:svd-transpose` and `exr:svd-norm-sigma`.
- A1 Chapter 14 in `Math3.A1`: centred data and the sample covariance matrix, which is positive semidefinite, principal directions and scores with the variance they explain, PCA by the SVD, the best subspace of a given dimension, and the best affine subspace through the mean, with 10 ties, and the Lean exercises `exr:pca-covariance-psd` and `exr:pca-trace`.
- F1 Chapter 6 in `Math3.F1`: relations as sets of pairs, reflexive, symmetric, antisymmetric and transitive relations, equivalence relations and equivalence classes, partitions and the count of equivalence relations on three elements, quotient sets and well-defined maps, the integers from pairs of natural numbers, partial and total orders with Hasse diagrams, greatest, least, maximal and minimal elements, and upper bounds and least upper bounds, with 23 ties, and the Lean exercises `exr:rel-lean-equivalence` and `exr:rel-lean-dvd-trans`.

## v0.2.1 (2026-12-15)

### Added

- A1 Chapter 6 in `Math3.A1`: linear maps, kernel and image, rank and nullity, the matrix of a map, change of basis and similarity, isomorphisms, the invertible matrix theorem and homogeneous coordinates, with 30 ties.
- F1 Chapter 1 in `Math3.F1`: statements and their truth values, the connectives as truth tables, logical equivalence, the laws of logic, tautologies and valid arguments, with 13 ties, and the Lean exercises `exr:stmt-lean-read` and `exr:stmt-lean-change` in `Exercises` and `Solutions`.
- F1 Chapter 4 in `Math3.F1`: sets and elements, subsets, union, intersection, difference and complement, the laws of the algebra of sets, indexed families, power sets and products with their counts, and Russell's paradox, with 21 ties, and the Lean exercises `exr:sets-lean-laws` and `exr:sets-power-set-induction`.

## v0.2.0 (2026-12-15)

### Added

- The Lake package `Math3` on Lean v4.36.0 and Mathlib v4.36.0, with the library `Math3Core` and one library for each volume of the first year: F1, A1, A2, N1, N2, D1 and P1.
- The attribute `@[book "label"]` in `Math3.Core`, which ties a declaration to a label of the handbook, and `lake exe bookexport`, which writes `book.json`. A golden test checks the output on the fixture `Math3Test.Fixture`.
- The library `S1` for the school volume S1 Numbers to 100: one module for each chapter, with the 14 propositions of the volume tied by `@[book]`, each with a complete proof. The reader of S1 sees no Lean.
- The library `S11` for the school volume S11 Expressions and Equations: one module for each chapter, with the 29 formal statements of the volume tied by `@[book]`.
- The library `S23` for the school volume S23 Vectors and Complex Numbers: the statements of Chapters 1 to 11, each tied to its label with `@[book]`.
- `lake exe checkimports`, which checks the imports of each file against the graph of volumes in `volumes.json`, and `lake exe checkaxioms`, which fails on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and on `sorry`.
- The libraries `Exercises`, where the stubs of the exercises hold `sorry`, and `Solutions`, with no `sorry`, with the sample exercise `exr:sum-of-two-evens` of F1. `scripts/ci.sh` builds both and scans the text of the main libraries and `Solutions` for `sorry`, `axiom` and other escape hatches.
- A1 Chapters 1 to 5 and 7 in `Math3.A1`: vectors, systems of linear equations, matrices, vector spaces and subspaces, independence, basis and dimension, and determinants, with each statement tied to its label by `@[book]`.
- `scripts/ci.sh`, which gets the Mathlib cache and builds each library, and the workflow `ci`.
