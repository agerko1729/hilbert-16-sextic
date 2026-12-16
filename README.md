# A sextic lower bound for Hilbert’s sixteenth problem

Let $H(n)$ be the supremum of the number of limit cycles of a real planar polynomial vector field of degree at most $n$, allowing infinity. The Lean 4 theorem [`Sextic.sextic`](Sextic/Result.lean) proves

$$
\liminf_{n\to\infty}\frac{H(n)}{n^6}\ge\frac{1}{29^6}.
$$

For each integer $n\ge 58$, put $b=2\lfloor n/58\rfloor$. [`Sextic.exact_shared`](Sextic.lean) proves the existence of **one field of exact degree $n$** with at least $N(n)=(b^2-1)b^4$ distinct limit cycles. Each counted cycle crosses the same open vertical ray exactly once, transversely. Its first-return multiplier is positive and differs from one.

The guaranteed count satisfies $N(n)=n^6/29^6+O(n^5)$. The theorem gives no upper bound on $H(n)$ or on the total number of cycles of the constructed field. The final coefficients are chosen by existence arguments.

**Proof note** · [Read the PDF](paper/sextic.pdf) · [Download](paper/sextic.pdf?raw=true) · [LaTeX source](paper/sextic.tex)

The theorem and its asymptotic consequence appear on page 1. Section 12 describes the [original Lean 4.19.0 project](https://github.com/agerko1729/hilbert-16-sextic/tree/32bc37a5002a0ccaef1b930fad5b1f53a6c3b6df). The instructions below apply to the Lean 4.35.0 port.

## Relation to earlier lower bounds

[Liu, Qin and Sun](https://arxiv.org/abs/2611.37789) give a lower bound of order $n^{2.221004}$. For each integer $m \ge 2$, [Lundberg](https://arxiv.org/abs/2612.01169) constructs a field of degree at most $12m$ with at least $m^4$ nested hyperbolic limit cycles. The present construction gives a sixth power of the degree by summing over real inverse branches in the return map of a single field. Neither earlier bound is a premise of the proof.

## Read the statements

A [limit cycle](Sextic/Orbit/Basic.lean) is the image of a global nonconstant solution with a positive period. Some open neighbourhood of the image contains no other whole nonconstant periodic orbit. Each distinct image counts once. The proof is independent of uniform finiteness and of bounds in lower degrees.

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) proves both statements in a separate environment.

| Theorem in `Sextic.Palomar` | Claim |
| --- | --- |
| `sextic` | The limit inferior above, with no hypotheses. |
| `isolated_trajectories` | For every $n\ge 58$, a field of exact degree $n$ and a family of $N(n)$ isolated periodic solutions with distinct images. |

[Statement.lean](Statement.lean) spells out the trajectory theorem using only Mathlib definitions in its type. It also proves $H(17\,400)>17\,400^4/2$. The stronger result about the [common section](Sextic/Shared.lean) and [first returns](Sextic/Crossing.lean) asserts local regularity near the counted returns. The annulus argument and the return map across the gaps are discussed only in the proof note.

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

The two `sorry` warnings when building `Challenge` are expected. They mark the statements to be checked. The proof does not import `Challenge`. [Compare.lean](Compare.lean) checks that the two theorem types and the nine definitions they use agree in the two environments. It also checks the proofs’ transitive axioms.

To replay both theorems **including their dependencies** in an empty Lean kernel environment, export them together and run the standalone checker.

```sh
lake env leanexport Solution -- Sextic.Palomar.sextic Sextic.Palomar.isolated_trajectories > .lake/build/targets.ndjson
lake env leanchecker --from-export .lake/build/targets.ndjson
```

Lean 4.35.0 accepted the export from the Windows build. It was 391,158,234 bytes with SHA-256 `d73a93cb9261ece4f5b3add667ed6e9571ad9c51d02bddfed7a9d9f7962c69c7`. The export is generated locally and is outside version control.

For the full Palomar mechanical check, run the [manual preflight](.github/workflows/palomar-preflight.yml) on the public commit and inspect its report. The [Comparator configuration](comparator.json) names the two theorems above and requests a check by the independent Nanoda kernel. The [metadata](formalization.yaml) records their correspondence with the proof note. The preflight does not register the result.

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

## Sources and licence

Alex Gerko maintains this project. OpenAI Codex assisted with the mathematical construction, the proof note, the Lean development and the port. The orbit definitions and parts of the flow and continuation proofs adapt Gerko’s earlier [Hilbert 16 work](https://github.com/agerko1729/hilbert-16-uniform). [Crossing.lean](Sextic/Crossing.lean) also credits his `TwoNests.Geometry.Isolation` development. Some credits refer to paths in earlier versions of these projects. The proof note has no byline and has not undergone independent mathematical peer review.

The [0BSD licence](LICENSE) covers the software. The proof note and its figure are outside the scope of that licence.
