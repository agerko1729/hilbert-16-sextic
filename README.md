# A sextic lower bound for the Hilbert number via nested limit cycles

Let $H(n)$ be the supremum of the number of limit cycles of a real planar polynomial vector field of degree at most $n$, allowing infinity. The Lean 4 theorem [`Sextic.sextic`](Sextic/Result.lean) proves

$$
\liminf_{n\to\infty}\frac{H(n)}{n^6}\ge\frac{1}{29^6}.
$$

For each integer $n\ge 58$, put $b=2\lfloor n/58\rfloor$. [`Sextic.exact_nested`](Sextic.lean) gives **one field of exact degree $n$** with at least $N(n)=(b^2-1)b^4$ **nested hyperbolic limit cycles**. They enclose a common point. Each crosses the same open vertical ray exactly once, transversely. One smooth first-return map is defined throughout the closed segment between the extreme intersections. Its derivative is positive and differs from one at each counted fixed point.

The guaranteed count satisfies $N(n)=n^6/29^6+O(n^5)$. The theorem gives no upper bound on $H(n)$ or on the total number of cycles of the constructed field. The final coefficients are chosen by existence arguments.

**Manuscript** · [Read the PDF, 15 pages](paper/hilbert-sextic.pdf) · [Download](paper/hilbert-sextic.pdf?raw=true) · [LaTeX source](paper/hilbert-sextic.tex)

[`Sextic.theorem_1_1`](Sextic.lean) collects the conclusions of Theorem 1.1 on page 1. The manuscript describes the Lean 4.19.0 supplement. This repository ports the expanded proof to Lean 4.35.0. The [earlier note](paper/sextic.pdf) accompanied the [original two-target project](https://github.com/agerko1729/hilbert-16-sextic/tree/32bc37a5002a0ccaef1b930fad5b1f53a6c3b6df).

## Relation to earlier lower bounds

[Liu, Qin and Sun](https://arxiv.org/abs/2611.37789) give a lower bound of order $n^{2.221004}$. For each integer $m \ge 2$, [Lundberg](https://arxiv.org/abs/2612.01169) constructs a field of degree at most $12m$ with at least $m^4$ nested hyperbolic limit cycles. The present construction gives a sixth power of the degree by summing over real inverse branches in the return map of a single field. Neither earlier bound is a premise of the proof.

## Read the statements

A [limit cycle](Sextic/Orbit/Basic.lean) is the image of a global nonconstant solution with a positive period. Some open neighbourhood of the image contains no other whole nonconstant periodic orbit. Each distinct image counts once. The proof is independent of uniform finiteness and of bounds in lower degrees.

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) proves all four statements in a separate environment.

| Theorem in `Sextic.Palomar` | Claim |
| --- | --- |
| `sextic` | The limit inferior above, with no hypotheses. |
| `isolated_trajectories` | For every $n\ge 58$, a field of exact degree $n$ and a family of $N(n)$ isolated periodic solutions with distinct images. |
| `nested_trajectories` | The same count and exact degree, with nesting, a common ray, hyperbolicity and a smooth first-return map across the entire segment. |
| `count_error` | The guaranteed count differs from $n^6/29^6$ by $O(n^5)$. |

[FullStatement.lean](FullStatement.lean) expresses the geometry directly in terms of trajectories and connected components. The [inside](Sextic/Nesting/Ray.lean) of each counted image is the single bounded complementary component containing the common point. In order of increasing ordinate, each subsequent cycle and its inside lie in the inside of the preceding cycle. The [first return](Sextic/Crossing.lean) has positive travel time and the open arc avoids the ray. The field, ray, cycles and return map are shared by all these conclusions.

[Statement.lean](Statement.lean) gives the simpler count in trajectory form and proves $H(17\,400)>17\,400^4/2$.

## Build and verify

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

For the full Palomar mechanical check, run the [manual preflight](.github/workflows/palomar-preflight.yml) on the public commit and inspect its report. The [Comparator configuration](comparator.json) names the four theorems above and requests a check by the independent Nanoda kernel. The [metadata](formalization.yaml) records their correspondence with Theorem 1.1. The preflight does not register the result.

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

## Sources and licence

Alex Gerko maintains this project. OpenAI Codex assisted with the mathematical argument, the manuscripts, the Lean development and the port. The orbit definitions and parts of the flow and continuation proofs adapt Gerko’s earlier [Hilbert 16 work](https://github.com/agerko1729/hilbert-16-uniform). [Crossing.lean](Sextic/Crossing.lean) also credits his `TwoNests.Geometry.Isolation` development. Some credits refer to paths in earlier versions of these projects. The manuscripts have no byline and have not undergone independent mathematical peer review.

The [0BSD licence](LICENSE) covers the software. The manuscripts and their figures are outside the scope of that licence.
