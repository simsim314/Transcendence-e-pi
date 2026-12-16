An elementary proof of the transcendence of e^a pi^b for rational exponents
===========================================================================

Michael Simkin, Independent Researcher, Tbilisi, Georgia

The entry point is MixedPowers.lean. Lean checks the theorem

    MixedPowers.transcendental_e_pi (a b : ℚ) (hne : a ≠ 0 ∨ b ≠ 0) :
      Transcendental ℚ (Real.exp 1 ^ (a : ℝ) * Real.pi ^ (b : ℝ))

Here the powers are real powers of positive real numbers. The condition
excludes (0,0), which would give the algebraic number 1. The result covers
positive, negative and zero exponents subject to that single restriction.
The same file proves the statements for e/π, π/e, eπ and π explicitly.

How the argument closes
-----------------------

Suppose π exp(r) is algebraic for a rational r. The lower-bound construction
gives positive integers G,Y,k,L and one nonzero array of integers p. It
chooses them so that 104 G² < Y and 8 (GY)² L ≤ k. Every original series
has zero coefficients through degree Y²k. Apply the upper bound to that
same p with N = Y²k. This gives Y²k ≤ 104 G² Y k, a contradiction.

No algebraicity assumption remains in the result. The case b = 0 uses the
separate shifted exponential polynomial on pages 3 and 4. For b ≠ 0, use
r = a/b and take the b-th rational power of π exp(r).

Finding the proofs
------------------

Names here omit the common namespace MixedPowers. The folder MixedPowers
contains the modules. The article is organized by mathematical purpose.

Opening reduction
  Reduction         algebraic_rpow, transcendental_rpow, from_two_cases

Model proof for e, pages 3 and 4
  Arithmetic, Box   Arithmetic.integral_coordinates, Box.collision
  Shift             Shift.derivative_at_shift, Shift.unshift_ne
  Derivatives       Derivatives.pairing, Derivatives.detects
  FirstBounds       FirstBounds.entry_bound, box_bound, sum_bound
  Zeros, FirstCase  Zeros.two_centers, FirstCase.transcendental_e

Step 1. The functions and the two arrays, pages 6 to 8
  Eisenstein        Eis.U_sum, V_sum, W_sum and Eis.inv₄, inv₆, inv₂
  Columns, Family   Fit.H_inv, Fit.F_transform, Fit.g_transform
  Expansion         Fit.delta_linear, Fit.H_series, Fit.g_series

Step 2. The derivative matrix and the enlarged space, pages 9 and 10
  Interpolation     Interpolation.prescribe, Interpolation.separates
  Grouping, Rows    Grouping.sum_of_ranks, Rows.positive, Rows.rank_sum
  Specialization    Specialization.all_pairs, by_frequency, by_replacement
  Independence      Specialization.injective
  Enlargement       Enlargement.original_rank, Enlargement.size

Step 2. The determinant, page 11
  Wronskian         Wron.nonvanishing by division and differentiation
  Cusp, Orders      Cusp.Regular.diff, Cusp.of_mem, Cusp.originals
  Determinant       Det.nonzero, Det.adapted
  Periodic          Cusp.descend eliminates the polynomial in z
  ChainRule, Action Chain.determinant, Action.translate, Action.modulus

Step 2. The one-circle bound on page 12 and the conclusion on page 18
  Circle            Circle.order proves 2πNν ≤ w using one circle
  Upper             Upper.analytic_bound, Upper.order_bound
  MixedPowers.lean  transcendental_pi_mul_exp, transcendental_e_pi

Step 3. Choosing the coefficients, pages 13 to 15
  Packing, Table    Fit.half, Fit.table_series, Fit.fit_series
  Height            Growth.Sizes.matrix_le, Growth.Sizes.solution

Step 4. From the analytic bounds to the vanishing result, pages 16 to 18
  Growth, Extract   Growth.shape_bound and the coefficient estimates
  Outer, Saving     Growth.Sizes.outer, Growth.Sizes.on_unit
  ShortArc, Orbit   ShortArc.disk_bound, ShortArc.covers
  Certificate       ShortArc.first_coefficient
  Series, Inversion ShortArc.coefficients_vanish, ShortArc.invert_arc
  AnalyticTest      ShortArc.no_early_coefficient
  Lower, Parameters Growth.Sizes.construct, Growth.from_algebraicity

Reading the guided article alongside the formal proof
-----------------------------------------------------

This edition changes the exposition. All 45 Lean source files agree byte
for byte with the preceding article package. The verification transcript
is the one produced for those sources. The overview on page 5 starts with the contradiction. The article then
proves the upper bound before the lower bound. Source comments may use the former order.
The main result remains MixedPowers.transcendental_e_pi.

Earlier sections       Guided article
1                      Model proof, pages 3 and 4
Overview               The plan for pi exp(lambda), page 5
2 and 3                Step 1, plus the prescribed conditions in step 3
4                      Step 3
5 and 6                Entry bounds in step 3 and analytic argument in step 4
7 and 8                Step 2, pages 9 and 10
9                      Step 2, page 11
10                     Step 2, page 12, and final contradiction on page 18
A and B                Appendices A and B, pages 19 and 20

Equation numbers
Earlier paper          Guided article
1 to 4                 1 to 4
5 to 11                9 to 15
12 to 15               5 to 8
16                     16

Scope and dependencies
----------------------

The project has one direct package dependency, mathlib, pinned by the Lake
manifest. It imports no earlier project or external proof of the target
theorem. All the auxiliary functions, estimated coefficients, finite
parameters, rank argument, Wronskian argument and final contradiction are
constructed in this project. The source contains no sorry, admit, added
axioms or native_decide.

The PDF includes independent undergraduate derivations of the Eisenstein
series formulas in Appendices A and B. Eisenstein.lean defines the three
integer series by their coefficients. It uses mathlib's general Fourier
expansion and transformation theorems to establish the same formulas.
In particular it uses E_qExpansion_coeff, hasSum_qExpansion_E2,
slash_action_eqn'' and E2_slash_action. The lattice-sum and integral
derivations in the appendices have not been separately formalized line
by line. The theorem being checked has no unproved transformation-law
hypotheses. Standard algebra, calculus and complex analysis also use mathlib.

Verification
------------

Lean 4.36.0
mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842

verification.txt is the complete transcript of the clean build and checks.

  1. The compiler rebuilds the 43 proof modules in dependency order.
  2. ArticleAudit.lean prints the statements and checks the transitive
     axiom dependencies of 44 declarations. Only propext, Classical.choice
     and Quot.sound are allowed.
  3. ArticleReplay.lean starts with Lean and library imports alone. It
     reads the compiled project modules, including private theorem bodies,
     and calls Lean.Kernel.Environment.replay on all 640 declarations.
     It requires the main theorem to be absent before replay and present
     afterward. This is a second pass through Lean's kernel. It uses the
     same Lean kernel and the same library as the build.
  4. Replay also reports any directly referenced external theorem whose
     type mentions Transcendental. The count is zero. This is a syntactic
     check on direct references.

Reproducing the checks
----------------------

Install Lean via elan and enter the directory containing lakefile.toml.
Use the toolchain pinned in lean-toolchain and the package revisions
in lake-manifest.json. Run the following commands in order.

    lake build MixedPowers
    lake env lean ArticleAudit.lean
    lake env lean ArticleReplay.lean

Lake may download or build several gigabytes of standard dependencies.
The included verification transcript came from a clean build with Lean
using precompiled mathlib dependencies of the pinned revision. The
project source and verification scripts are included here. Compiled
objects and the machine-specific cache setup are omitted.

To check the integrity of the files on a system with GNU coreutils, run

    sha256sum -c SHA256SUMS

The TeX manuscript is self-contained and compiles independently.
