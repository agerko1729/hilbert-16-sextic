# Manuscript versions

## Current manuscript

[A sextic lower bound for the Hilbert number via nested limit cycles](v2/hilbert-sextic.pdf)
is the 25-page revision. Theorem 1.1 appears on page 1.
Sections 2 and 8 include the exact trace degree and the degree,
intersection and equilibrium estimates. Appendix A identifies the
corresponding Lean statements.

- [Download the PDF](v2/hilbert-sextic.pdf?raw=true)
- [Read the abstract](v2/abstract.txt)
- [Compile the self-contained LaTeX source](v2/hilbert-sextic.tex) with two passes of pdfLaTeX.
- [Build the Lean 4.19.0 supplement](v2/SexticProof/README.md) or read its [verification report](v2/SexticProof/extended-check.txt).
- From `paper/v2`, run `sha256sum -c SHA256SUMS` to check all files against the [manifest](v2/SHA256SUMS).

## Earlier manuscripts

The [15-page manuscript](hilbert-sextic.pdf) and [source](hilbert-sextic.tex)
are kept at the paths cited by the [four-target Lean 4.35.0 project at `7f2d426`](https://github.com/agerko1729/hilbert-16-sextic/tree/7f2d426f0f47f1c041b66e2c82e322130ea2b876).
The earlier wording calls the shared first-return map smooth. The
formal statement at that commit already uses the analytic order.

The [original proof note](sextic.pdf) and [source](sextic.tex) accompanied
the [two-target Lean 4.19.0 project](https://github.com/agerko1729/hilbert-16-sextic/tree/32bc37a5002a0ccaef1b930fad5b1f53a6c3b6df).

The [software license](../LICENSE) excludes the manuscripts and
their figures.
