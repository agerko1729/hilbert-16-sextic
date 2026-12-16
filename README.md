# A sextic lower bound for the Hilbert number via nested limit cycles

**Current manuscript (25 pages)** · [Read the PDF](paper/v2/hilbert-sextic.pdf) · [Download](paper/v2/hilbert-sextic.pdf?raw=true) · [LaTeX](paper/v2/hilbert-sextic.tex) · [Lean supplement](paper/v2/SexticProof/README.md)

Let $H(n)$ be the supremum of the number of limit cycles of a real planar polynomial vector field of degree at most $n$, allowing infinity. The Lean 4 theorem [`Sextic.sextic`](Sextic/Result.lean) proves

$$
\liminf_{n\to\infty}\frac{H(n)}{n^6}\ge\frac{1}{29^6}.
$$

For each integer $n\ge 58$, put $b=2\lfloor n/58\rfloor$. [`Sextic.exact_nested`](Sextic.lean) gives **one field of exact degree $n$** with at least $N(n)=(b^2-1)b^4$ **nested hyperbolic limit cycles**. They enclose a common point. Each crosses the same open vertical ray exactly once, transversely. One first-return map is real analytic at every point of the closed segment between the extreme intersections, including both endpoints. Its derivative is positive and differs from one at each counted fixed point.

The guaranteed count satisfies $N(n)=n^6/29^6+O(n^5)$. The theorem gives no upper bound on $H(n)$ or on the total number of cycles of the constructed field. The final coefficients are chosen by existence arguments.

## Which Lean project to use

| Project | Results | Verification record |
|---|---|---|
| [Lean 4.19.0 supplement](paper/v2/SexticProof/README.md) | Theorem 1.1, Remark 1.2, Table 1, Lemma 2.2 and the results of Section 8 | [Kernel replay, including the library dependencies](paper/v2/SexticProof/extended-check.txt) |
| [Lean 4.35.0 project at the repository root](Sextic.lean) | Theorem 1.1, with four statements checked by Palomar | [Local build, replay and comparison](verification.txt) |

Appendix A of the paper describes the first project. It proves the
exact trace degree, both bounds on the prescribed count, the estimate
for distinct projective intersections and the bounds on the number of
equilibria. The [joint trajectory statement](paper/v2/SexticProof/Extras/Trajectory.lean)
gives the equilibria and nested cycles of the same field. These
additional results are outside the root Comparator configuration.

The two projects have independent build directories and locked
dependencies. For the supplement, change to `paper/v2/SexticProof`
and follow its [build instructions](paper/v2/SexticProof/README.md#verify-the-entire-revision).
The remaining build and proof notes below describe the root project.
The [version guide](paper/README.md) links to the earlier manuscripts
and explains how to check the files.

## Relation to earlier lower bounds

Recent preprints report lower bounds of order $n^{2.221004}$
([Liu, Qin and Sun](https://arxiv.org/abs/2611.37789v1)) and
fourth-power growth in a single nest
([Lundberg](https://arxiv.org/abs/2612.01169v1),
[Lu, Ni and Wu](https://zenodo.org/records/24739282) and
[Lu](https://zenodo.org/records/24818843)). The improvement here is
asymptotic. See Section 1 of the paper for the finite-degree comparisons.

## The Lean 4.35.0 statements

A [limit cycle](Sextic/Orbit/Basic.lean) is the image of a global nonconstant solution with a positive period. Some open neighbourhood of the image contains no other whole nonconstant periodic orbit. Each distinct image counts once. The proof is independent of uniform finiteness and of bounds in lower degrees.

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) proves all four statements in a separate environment.

| Theorem in `Sextic.Palomar` | Claim |
| --- | --- |
| `sextic` | The limit inferior above, with no hypotheses. |
| `isolated_trajectories` | For every $n\ge 58$, a field of exact degree $n$ and a family of $N(n)$ isolated periodic solutions with distinct images. |
| `nested_trajectories` | The same count and exact degree, with nesting, a common ray, hyperbolicity and a real analytic first-return map across the entire segment. |
| `count_error` | The guaranteed count differs from $n^6/29^6$ by $O(n^5)$. |

[FullStatement.lean](FullStatement.lean) expresses the geometry directly in terms of trajectories and connected components. The [inside](Sextic/Nesting/Ray.lean) of each counted image is the single bounded complementary component containing the common point. In order of increasing ordinate, each subsequent cycle and its inside lie in the inside of the preceding cycle. The [first return](Sextic/Crossing.lean) has positive travel time and the open arc avoids the ray. The field, ray, cycles and return map are shared by all these conclusions. In the pinned Mathlib, `ContDiffAt ℝ ⊤ P y` implies `AnalyticAt ℝ P y` by [`ContDiffAt.analyticAt`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Defs.lean#L977).

[Statement.lean](Statement.lean) gives the simpler count in trajectory form and proves $H(17\,400)>17\,400^4/2$.

## Verify the Lean 4.35.0 project

With Git and [elan](https://github.com/leanprover/elan) installed, run these commands from the project root. The [toolchain](lean-toolchain) pins Lean 4.35.0 and the [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its dependencies.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
lake build +Challenge
lake env lean --run Compare.lean
```

The [audit](Audit.lean) prints the definitions, theorem types and transitive axioms. The main results use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](Replay.lean) reconstructs the safe proof declarations in Lean’s kernel at trust level zero. It trusts the external libraries and skips unsafe and partial compiler entries. It rejects project axioms, direct uses of `sorryAx` and conflicting repeated declarations.

The four `sorry` warnings when building `Challenge` mark the statements to be checked. The proof does not import `Challenge`. [Compare.lean](Compare.lean) compares the four theorem types, the nine shared definitions and the local auxiliary declarations they reference, including generated proofs. It checks the proofs’ transitive axioms. [Orbit/Basic.lean](Sextic/Orbit/Basic.lean) has the same Mathlib imports as the challenge to keep the implicit arguments of the ODE definition identical.

To replay the four theorems **including their dependencies** in an empty Lean kernel environment, export them together and run the standalone checker.

```sh
lake env leanexport Solution -- Sextic.Palomar.sextic Sextic.Palomar.isolated_trajectories Sextic.Palomar.nested_trajectories Sextic.Palomar.count_error > .lake/build/targets.ndjson
lake env leanchecker --from-export .lake/build/targets.ndjson
```

Lean 4.35.0 accepted the export from the Windows build. It was 413,461,207 bytes with SHA-256 `cd5eefedbf8285c20972bbf0d6f9d50171a9fe720e873fbcc15cb522ea9b323c`. The export is generated locally and is outside version control.

The [GitHub preflight](https://github.com/agerko1729/hilbert-16-sextic/actions/runs/49839942476) and [Palomar’s mechanical verification](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49842360494) passed on the [standalone Lean 4.35.0 project at `c50789e`](https://github.com/agerko1729/hilbert-16-sextic/tree/c50789e3d6953b91a1cdb10a19ba9900d0f7bf4a). Con Ron and Nanoda accepted all four targets. The root project here has the same Lean sources, [Comparator configuration](comparator.json), [metadata](formalization.yaml) and [local verification report](verification.txt).

To repeat the full check, select `codex/palomar-sextic` in the [manual preflight](https://github.com/agerko1729/hilbert-16-sextic/actions/workflows/palomar-preflight.yml) and inspect `mechanical-report.json`. Palomar checks every Lean source in the commit. The standalone branch contains the 4.35.0 project and cites the manuscripts by commit. The `main` branch also contains the manuscripts, figures and the separate 4.19.0 project.

The [verification report](verification.txt) includes the check results and SHA-256 digests. To regenerate it offline with Python 3.10+ and a **new** output directory, use

```sh
python recheck.py /path/to/lean /path/to/.lake/packages /path/to/new-output 4
```

The [script](recheck.py) uses prebuilt dependencies obtained through Lake. It compiles the proof into the new directory, runs the audit, replay and comparison, then writes the report there. The last argument sets the number of simultaneous Lean processes.

## Proof map

| Step | Main files | What is proved |
|---|---|---|
| Rational inverse branches | [PowerScales](Sextic/PowerScales.lean), [RealSpectrum](Sextic/RealSpectrum.lean), [PairScale](Sextic/PairScale.lean), [SignScales](Sextic/SignScales.lean), [SpectrumExistence](Sextic/SpectrumExistence.lean) | One common choice of scales and sign polynomial leaves one nonreal conjugate pair on each window. |
| Polynomial trace | [DegreeTrace](Sextic/DegreeTrace.lean), [DegreeData](Sextic/DegreeData.lean), [DegreeSpectrum](Sextic/DegreeSpectrum.lean) | The sum over the complex roots, counted with multiplicity, has degree at most $m+1$. Removing it from the real sum isolates the pair. |
| Distant turns | [Turning](Sextic/Turning.lean), [FarCorrection](Sextic/FarCorrection.lean), [FarGeometry](Sextic/FarGeometry.lean), [Corrected](Sextic/Corrected.lean) | A polynomial correction at two real turns recovers the trace in $C^1$. |
| Reversible passage | [Passage](Sextic/Passage.lean), [PassageLift](Sextic/PassageLift.lean), [PassageFamily](Sextic/PassageFamily.lean), [PassageCentral](Sextic/PassageCentral.lean), [PassageLeg](Sextic/PassageLeg.lean) | The inner excursion reaches the signed power $a^K$ in the limiting chart. Finite-width arcs have the required limiting first variations. |
| One circuit | [TailLeg](Sextic/TailLeg.lean), [PassageReady](Sextic/PassageReady.lean), [DegreeOrdinary](Sextic/DegreeOrdinary.lean), [ReferenceCircuit](Sextic/ReferenceCircuit.lean), [Circuit](Sextic/Circuit.lean) | Positive-time solution arcs join, avoid earlier hits of the return section and produce the summed first variation. |
| Simultaneous parameter choices | [DegreeFill](Sextic/DegreeFill.lean), [FirstVariation](Sextic/FirstVariation.lean), [JetApprox](Sextic/JetApprox.lean), [Assembly](Sextic/Assembly.lean) | One positive perturbation and one width work on all windows. |
| Field and isolated cycles | [Degree](Sextic/Degree.lean), [DegreeTransfer](Sextic/DegreeTransfer.lean), [Phase](Sextic/Phase.lean), [Bands](Sextic/Bands.lean), [Isolation](Sextic/Isolation.lean), [Shared](Sextic/Shared.lean), [Exact](Sextic/Exact.lean) | Clear denominators, shear, control total degree, and get isolated periodic images on one section. |
| Final deduction | [Asymptotics](Sextic/Asymptotics.lean), [AsymptoticError](Sextic/AsymptoticError.lean), [Result](Sextic/Result.lean), [project entry point](Sextic.lean) | The lower bound, the $O(n^5)$ loss, exact degree and the shared section. |

Some intermediate statements take `CircuitReturn` or `ReturnApproximation` as a premise. These propositions are proved by `Sextic.circuit_return` and `Sextic.return_approximation` and discharged in the public results. Neither is an axiom.

### Nesting and the return between cycles

Section 6.2 of the manuscript deals with the geometry of the nest and the trajectories between consecutive cycles. In Lean, [`Sextic.nesting`](Sextic/Nested.lean) connects points off an orbit to one of two short normal offsets. A signed defining function and the transverse ray crossing distinguish the two complementary components.

In [Clock](Sextic/Clock.lean) and [Trap](Sextic/Trap.lean), a function increasing at a uniformly positive rate bounds the time needed to cross each trapezoid. [GapHalves](Sextic/GapHalves.lean) and [GapBetween](Sextic/GapBetween.lean) join the two arcs of the return. [GapExtend](Sextic/GapExtend.lean) handles the endpoints. [Whole](Sextic/Whole.lean) proves `whole_approximation`, choosing the same parameters for the interval of first returns and for all the displacement estimates. [Full](Sextic/Full.lean) preserves these properties in the exact-degree field.

## Sources and license

Alex Gerko maintains this project. OpenAI Codex assisted with the mathematical argument, the manuscripts, the Lean development and the port. The orbit definitions and parts of the flow and continuation proofs adapt Gerko’s earlier [Hilbert 16 work](https://github.com/agerko1729/hilbert-16-uniform). [Crossing.lean](Sextic/Crossing.lean) also credits his `TwoNests.Geometry.Isolation` development. Some credits refer to paths in earlier versions of these projects. The manuscripts have no byline. The verification records describe machine checks. No journal acceptance or independent human peer review is claimed.

The [Zero-Clause BSD license (0BSD)](LICENSE) covers the software in both projects. The [supplement](paper/v2/SexticProof/README.md#credits-and-software-notice) identifies each adaptation and preserves the inherited notice. The manuscripts and figures are excluded. External dependencies retain their own licenses.
