# A sextic lower bound for the Hilbert number via nested limit cycles

The [full verification instructions](#verify-the-entire-revision) apply to
Theorem 1.1, Lemma 2.2, the results of Section 8 and the numerical
comparisons. The [latest kernel report](extended-check.txt) covers all
of these statements.

## Main result

[`Sextic.theorem_1_1`](Sextic.lean) proves all of Theorem 1.1, including
the geometric conclusions of Section 6.2. It has no hypotheses.

For each integer $n\ge58$ let $b=2\lfloor n/58\rfloor$ and
$N(n)=(b^2-1)b^4$. [`Sextic.exact_nested`](Sextic.lean) gives a real
planar polynomial vector field of total degree exactly $n$ and a family
of $N(n)$ distinct hyperbolic limit cycles. One open vertical ray meets
each counted cycle transversely at just one point. The cycles enclose a
common point. In order of increasing ordinate on the ray, each cycle
and its bounded complementary component lie inside every preceding
cycle. One real analytic first-return map is defined throughout the closed
segment between the extreme intersections. Its multiplier at each
counted intersection is positive and different from one.

The guaranteed count and the Hilbert number satisfy

$$
N(n)=\frac{n^6}{29^6}+O(n^5),\qquad
\liminf_{n\to\infty}\frac{H(n)}{n^6}\ge\frac{1}{29^6}.
$$

Here $H(n)$ is the supremum of the number of limit cycles over real
planar fields of degree at most $n$, allowing infinity. The theorem
gives no upper bound on $H(n)$ or on the number of other cycles of the
constructed field. The final coefficients are chosen by existence
arguments.

## Inspect the theorem

- [FullStatement.lean](FullStatement.lean) states the finite-degree result as
  `nested_trajectories`. Its type uses only Mathlib definitions. The field,
  global periodic trajectories, ray and return function are shared by
  all the conclusions. Each return has a positive time, an ODE solution
  and a proof that the open arc misses the ray.
- [Full.lean](Sextic/Full.lean) defines `NestedCycles`. The
  [interior](Sextic/Nesting/Ray.lean) is the union of the bounded
  connected components of the complement. For every counted cycle
  it equals the single component containing the common point.
- [Orbit/Basic.lean](Sextic/Orbit/Basic.lean) defines the Hilbert number.
  Each nonconstant periodic orbit is counted by its image. Isolation
  requires an open neighborhood containing no other whole periodic
  image. [Crossing.lean](Sextic/Crossing.lean) defines first returns.
- [Statement.lean](Statement.lean) also gives the count in trajectory
  form and checks $H(17\,400)>17\,400^4/2$.
- [Consequences.lean](Consequences.lean) checks that the stated
  differentiability order implies real analyticity and verifies both
  inequalities in the comparison with Pedregal at degree 40,600.
- [Thresholds.lean](Thresholds.lean) compares $N(n)$ with both
  expressions in [Pedregal, version 4, Theorem 1.2](https://arxiv.org/pdf/2103.07193v4#page=3).
  For $n\ge58$, `Sextic.pedregal_thresholds` gives a strict inequality
  exactly on $[38570,38574]\cup[38628,38661]\cup[38686,\infty)$.
  This is an arithmetic statement about the count in Theorem 1.1.
  It uses integer polynomials for twice the proposed upper bound.
- [Audit.lean](Audit.lean) prints definitions, theorem types and
  transitive axiom dependencies. [verification.txt](verification.txt)
  records the results and the SHA-256 hashes of the verification inputs.

## Verify the entire revision

Use Lean 4.19.0 with Lake and Git. The [manifest](lake-manifest.json)
pins Mathlib to `c44e0c8ee63ca166450922a373c7409c5d26b00b` and also
records the eight other library revisions. From this directory, run

```sh
lake exe cache get
lake build
lake -f lakefile-extras.toml build
lake -f lakefile-extras.toml env lean --trust=0 -DautoImplicit=false -DwarningAsError=true AuditAll.lean
lake -f lakefile-extras.toml env lean --trust=0 -DautoImplicit=false -DwarningAsError=true -s32768 --run ReplayAll.lean
```

On a fresh installation the first command needs network access. The
[original configuration](lakefile.toml) builds the main proof library.
The [extended configuration](lakefile-extras.toml) also builds the
four separate statement modules and the modules imported by
[Extras.lean](Extras.lean). Both configurations use the same manifest,
disable automatic implicit parameters and treat warnings as errors.

### Scope and outcome

[The verification record](extended-check.txt) gives the inputs,
commands, build output and results. [AuditAll.lean](AuditAll.lean)
prints the transitive axiom dependencies of 38 named theorems.
[ReplayAll.lean](ReplayAll.lean) requires all 38 to be present. It
starts with every safe declaration from the 171 project modules,
recursively collects its dependencies and submits them to Lean's
kernel at trust level zero in an initially empty environment.
It compares the reconstructed declarations with those in the input.

The replay checked 53,370 declarations, including 41,128 theorems.
Of these declarations 3,228 came from the project and 50,142 from the
libraries. The only axioms were `propext`, `Classical.choice` and
`Quot.sound`. The kernel supplied the quotient primitives.
The 534 unsafe project entries were compiler-generated definitions
and stubs. No safe project entry referred to them. There were no
partial entries.

This verification used newly fetched checkouts of all nine pinned
revisions and a new download of the Mathlib cache on the same host.
The rechecking environment imports no compiled library modules.
The program reads the proof terms from compiled files in a separate
environment and relies on well-formed inputs, Lean's own kernel
and the host. The libraries were not rebuilt in full from source.
The checks do not establish theorems cited from other authors.

### Earlier verification records

Three earlier reports cover the unchanged main proof library.

- [verification.txt](verification.txt) records an offline build of
  117 modules, the original statement checks and [Replay.lean](Replay.lean),
  which checks the safe project entries against imported libraries.
- [closure.txt](closure.txt) records the check of `Consequences.lean` and
  [ReplayClosure.lean](ReplayClosure.lean). The latter starts from
  `Sextic.theorem_1_1` and `nested_trajectories`. It reconstructs
  49,038 declarations in an empty kernel environment.
- [upstream-check.txt](upstream-check.txt) records a repeat build of
  these inputs, a comparison with the Windows Lean 4.19.0 release
  and a separate check of `Thresholds.lean`. The new verification
  includes the threshold theorem in the kernel replay.

After the build above, the two earlier replays can be run with

```sh
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true --run Replay.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true -s32768 --run ReplayClosure.lean
```

For the offline build in the first report, use Python 3.10 or later,
a directory containing the pinned dependencies and a new output path.

```sh
python recheck.py /path/to/lean /path/to/.lake/packages /path/to/new-output 4
```

The last argument limits the number of concurrent Lean processes.
This [script](recheck.py) runs the original checks only. Use the
extended Lake configuration and `ReplayAll.lean` above to include
Lemma 2.2, Section 8 and Table 1.

## Correspondence with the manuscript

Module names in the table are relative to `Sextic/`.

| Section | Main modules |
|---|---|
| 2. Real branches, conjugate pair and trace | `RealSpectrum`, `PairScale`, `SignScales`, `SpectrumExistence`, `DegreeTrace`, `DegreeSpectrum` |
| 3. Turning points and energy correction | `Turning`, `FarGeometry`, `FarCorrection`, `Corrected` |
| 4–5. Reversible passage and convergence | `Passage`, `PassageLift`, `PassageFamily`, `PassageCentral`, `PassageLeg` |
| 6–6.1. First variation and isolated returns | `ReferenceCircuit`, `Circuit`, `FirstVariation`, `JetApprox`, `Isolation`, `Shared` |
| 6.2. Nesting | `Nesting/`, `Nested` |
| 6.2. Return on the whole interval | `GapHull`, `GapSides`, `Clock`, `ClockBounds`, `ClockTrap`, `Trap`, `GapHalves`, `GapArc`, `GapBetween`, `GapInterval`, `GapExtend`, `Whole` |
| 7. Polynomial approximation, exact degree and count | `Degree`, `DegreeTransfer`, `Exact`, `Full`, `Asymptotics`, `AsymptoticError`, `Result` |

### Lemma 2.2 and Table 1

All theorem names below, except for the two direct trajectory
statements, are in the namespace `Sextic`.

- [Trace.lean](Extras/Trace.lean) proves `lemma_2_2` for every even
  $m\ge2$ and every $k\ge2m$. The scales are positive and the squared
  pole locations are distinct. For every complex energy the trace sums
  over all roots with multiplicity. A unique real polynomial represents
  it. Its degree is $1+\lfloor k/m\rfloor$ and its leading coefficient
  is strictly positive. `TraceExtra.completeTrace_formula` also gives
  that coefficient. [TraceNewton.lean](Extras/TraceNewton.lean) uses
  Newton sums. Each factor $(1-L_jv)^{-1}$ in the formula is expanded
  through degree $m-1$, sufficient for the coefficient of $v^{k\bmod m}$.
  `completeTrace_selected` specializes to $k=m^2+1$.
- [Benchmarks.lean](Extras/Benchmarks.lean) proves `Benchmarks.table`.
  In each row it verifies the first degree of strict excess and the
  least degree from which strict excess persists. The comparisons with
  the four monomials use exact integers after clearing denominators.

### Section 6.2

[`Sextic.nesting`](Sextic/Nested.lean) uses the unique transverse
ray intersection to distinguish the two complementary components.
Every point off the periodic image can be joined within the
complement to one of two nearby points, one on each side of the
curve along its normal. The two sides lie in distinct components.
At the unique intersection with the ray, the portion below the curve
belongs to the unbounded component. The portion above the intersection
belongs to the bounded one. Disjointness of the images then gives
strict inclusion of the successive interiors.

In Proposition 6.2, [`horizontal_clock`](Sextic/Clock.lean) constructs
a function increasing at a uniformly positive rate, and
[`trap_cross`](Sextic/Trap.lean) gives finite crossing time in each
trapezoid. [`Gap.halves`](Sextic/GapHalves.lean) takes trajectories
from the lower to the upper ray in both time directions.
[`Gap.between`](Sextic/GapBetween.lean) joins arcs at the same upper
intersection. [`Gap.extend`](Sextic/GapExtend.lean) treats the moving
images of the two endpoint returns. The proof needs no general
Poincaré–Bendixson theorem.

[`whole_approximation`](Sextic/Whole.lean) makes these returns and
the displacement estimates on every selected interval hold for the
same positive width and perturbation. [Full.lean](Sextic/Full.lean)
preserves the returns through the polynomial approximation and shear.
Thus the approximation premise of `exact_nested_of_whole` is discharged
in `exact_nested`.

The manuscript uses $\Omega$ for `Sextic.Degree.L`.
In `Sextic.Clock`, the names `N`, `den`, `E`, `ν` and `H`
denote $\psi$, $\Lambda$, $\sigma_\rho$, $\varphi$ and $\mathcal T$,
respectively. The regularization parameter `δ` there is $\vartheta$
in the manuscript.

### Section 8.1

[Balance.lean](Extras/Balance.lean) proves `proposition_8_1` for the
lifted and cleared field. Only its horizontal component needs the
degree bound. The proof derives the restrictions from the
[coefficients of the field](Extras/BalanceDegree.lean) and the exact
trace degree. `Balance.arbitrary_bound` gives
$(m-1)(K-1)<n^6/66^3$ for arbitrary real $W$.
`Balance.paired_bound` gives $(m-1)(K-1)<n^6/(16\cdot66^3)$ for
the [sign polynomial from Section 2](Extras/BalanceSigns.lean).
The product takes two quadratic factors at each scale where a
negative sign is required. Its degree is $6m$. These bounds constrain only the prescribed
count. [Growth.lean](Extras/Growth.lean) checks the degree cost of
the substitution and the ratio between the two coefficients discussed
on page 19.

### Section 8.2

[RationalDegree.lean](Extras/RationalDegree.lean) gives the reduced
rational degrees of $g$ and $f$ and the exact bidegrees of the two
cleared equations (8.1). [Projective.lean](Extras/Projective.lean)
proves `Residue.Projective.two_equations`. It bounds the number of
distinct common zeros off the common curve components in
$\mathbb P^1(\mathbb C)\times\mathbb P^1(\mathbb C)$ by $6m(K+5m)$.
The count includes nontransverse points and points at infinity.
Each such point is counted once.

A projective coordinate is a complex number or the point at infinity.
[ProjectiveCommon.lean](Extras/ProjectiveCommon.lean) verifies that
the criterion for being off the common components is independent of
the chart. [AffineBound.lean](Extras/AffineBound.lean) uses polynomial
interpolation and the dimension of the space of multiples of the two
coprime equations in a rectangle of bidegrees.

In [ResidueSelected.lean](Extras/ResidueSelected.lean),
`Residue.selected_transverse` connects a simple zero of the real
profile (1.3) to a transverse intersection for the conjugate pair.
`Residue.selected_windows` produces the intervals, the pairs and
the simple zeros simultaneously. `Residue.window_bound` uses
injectivity to give the same bound on their number. The auxiliary
calculation is separate from Lu's theorem on a moving residue,
which we cite without formalizing it.

### Section 8.3

[Equilibria.lean](Extras/Equilibria.lean) proves `proposition_8_2`
for every $n\ge58$. The same degree-$n$ field and the same $N(n)$
cycles satisfy all the geometric conclusions of Theorem 1.1.
At least $3b^2-3$ distinct real equilibria lie inside **every**
counted cycle. There are at most $n(27b-1)$ equilibria in the
entire real plane. The type of
[`equilibria_and_trajectories`](Extras/Trajectory.lean) expresses
all these conclusions using only Mathlib definitions. The extended
cardinality `encard` is infinite on infinite sets, so the upper
bound implies finiteness.

- [LowerRectangle.lean](Extras/LowerRectangle.lean) proves the
  rectangle form of the Poincaré–Miranda theorem. [Lower.lean](Extras/Lower.lean)
  finds an equilibrium in each of the disjoint rectangle interiors.
- [Avoid.lean](Extras/Avoid.lean) and [Enclosure.lean](Extras/Enclosure.lean)
  keep the selected trajectories disjoint from the closed box and
  put its image under the shear inside every cycle.
- [Upper.lean](Extras/Upper.lean) uses a coefficient matrix polynomial
  in the reciprocal of the shear parameter. Its determinant is
  nonzero at zero. [Triangular.lean](Extras/Triangular.lean) and
  [Interpolation.lean](Extras/Interpolation.lean) give the cardinality
  bound for the actual field for all sufficiently small positive shear
  parameters. `equilibrium_growth` in [Growth.lean](Extras/Growth.lean)
  gives the quadratic order of both bounds.

## Credits and software notice

The following table lists the seventeen files adapted for the main
proof library and its original replay. Both source projects used Lean 4.19.0. The earlier
`Hilbert16` project supplied the first ten entries. The unpublished
`TwoNests` project, which also included modules under `Hilbert16/`,
supplied the rest. All adapted files are in this archive. Neither
earlier project is required for the build.

A. Gerko's project cited in the software credits of Appendix A,
[hilbert-16-uniform at af7ca30](https://github.com/agerko1729/hilbert-16-uniform/tree/af7ca30d0696420ea7149856c6a52b07fa7e66d5),
is a separate public Lean 4.35.0 release. Its sources differ from the
earlier versions used here. The earlier project names in the source
headers refer to the corresponding Lean 4.19.0 developments.

| Adapted file in this directory | Earlier project | Source file in that project |
|---|---|---|
| [`Replay.lean`](Replay.lean) | `Hilbert16` | `Replay.lean` |
| [`Sextic/Orbit/Arc.lean`](Sextic/Orbit/Arc.lean) | `Hilbert16` | `Hilbert16/Arc.lean` |
| [`Sextic/Orbit/Basic.lean`](Sextic/Orbit/Basic.lean) | `Hilbert16` | `Hilbert16/Basic.lean` |
| [`Sextic/Orbit/Disjoint.lean`](Sextic/Orbit/Disjoint.lean) | `Hilbert16` | `Hilbert16/Disjoint.lean` |
| [`Sextic/DegreeContinuation.lean`](Sextic/DegreeContinuation.lean) | `Hilbert16` | `Hilbert16/Continuation.lean`, `Hilbert16/Period/Reach.lean` |
| [`Sextic/DegreeFlow.lean`](Sextic/DegreeFlow.lean) | `Hilbert16` | `Hilbert16/LocalFlow/Velocity.lean` |
| [`Sextic/DegreeFlowCurves.lean`](Sextic/DegreeFlowCurves.lean) | `Hilbert16` | `Hilbert16/LocalFlow/Curves.lean` |
| [`Sextic/DegreeFlowFamily.lean`](Sextic/DegreeFlowFamily.lean) | `Hilbert16` | `Hilbert16/LocalFlow/Family.lean` |
| [`Sextic/DegreeFlowImplicit.lean`](Sextic/DegreeFlowImplicit.lean) | `Hilbert16` | `Hilbert16/LocalFlow/Implicit.lean` |
| [`Sextic/DegreeOrdinaryFlow.lean`](Sextic/DegreeOrdinaryFlow.lean) | `Hilbert16` | `Hilbert16/LocalFlow/Velocity.lean` |
| [`Sextic/Crossing.lean`](Sextic/Crossing.lean) | `TwoNests` | `TwoNests/Geometry/Isolation.lean` |
| [`Sextic/Nesting/Cover.lean`](Sextic/Nesting/Cover.lean) | `TwoNests` | `Hilbert16/Crossing/Cover.lean` |
| [`Sextic/Nesting/Global.lean`](Sextic/Nesting/Global.lean) | `TwoNests` | `Hilbert16/Crossing/Global.lean` |
| [`Sextic/Nesting/Implicit.lean`](Sextic/Nesting/Implicit.lean) | `TwoNests` | `Hilbert16/Rotation/Implicit.lean` |
| [`Sextic/Nesting/Level.lean`](Sextic/Nesting/Level.lean) | `TwoNests` | `Hilbert16/Crossing/Level.lean` |
| [`Sextic/Nesting/Nearest.lean`](Sextic/Nesting/Nearest.lean) | `TwoNests` | `Hilbert16/Crossing/Nearest.lean` |
| [`Sextic/Nesting/Side.lean`](Sextic/Nesting/Side.lean) | `TwoNests` | `TwoNests/Geometry/Side.lean` |

Four additional files adapt material from the companion Lean 4.19.0
project *Degree limits for the inverse-branch construction*.
The proofs needed here are included in full.

| Adapted file | Sources in the companion project |
|---|---|
| [Extras/TraceNewton.lean](Extras/TraceNewton.lean) | `Iteration/Trace.lean`, `Iteration/TraceDegree.lean` |
| [Extras/Trace.lean](Extras/Trace.lean) | `Iteration/TraceGeneral.lean` |
| [Extras/BalanceDegree.lean](Extras/BalanceDegree.lean) | `Iteration/Axes.lean`, `Iteration/Vertical.lean`, `Iteration/Horizontal.lean` |
| [Extras/BalanceCount.lean](Extras/BalanceCount.lean) | `Iteration/Budget.lean` |

The [Zero-Clause BSD license (0BSD)](LICENSE) covers the software in
this directory, including the Lean proofs and verification scripts.
The [upstream software notice](LICENSE.upstream) for inherited code
is preserved unchanged. The manuscript and figures are outside the
scope of this license. External dependencies keep their own licenses.

AI tools including OpenAI Codex assisted with the mathematical argument,
formalization, verification and exposition.
