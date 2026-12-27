# The Simplest Equivalence of Indefinite Binary Quadratic Forms

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25678320](https://doi.org/10.5281/zenodo.25678320)

[Read the paper (PDF)](paper/gauss.pdf) · [LaTeX source](paper/gauss.tex) · [Lean 4.33.1 sharpness proof](lean/GaussTwo.lean) · [Verification scripts](code/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In articles 203 and 204 of the *Disquisitiones Arithmeticae* (1801), Carl Friedrich Gauss observed that multiplying the equivalence matrix $M_0$ produced by his reduction algorithm (articles 183 and 196) by powers of the fundamental Pell automorph $U_f$ gives simpler transformations, remarking that the simplest usually occurs at exponent $0$ or $\pm 1$ while omitting a general bound. Answering Question 2 of *Forgotten Open Questions II* across all three entrywise matrix norms ($\ell^2$ Frobenius, $\ell^\infty$ maximum entry, and $\ell^1$ entry sum):

1. **Sharp universal bound $E = 2$:** For every nonsquare $D > 0$, every admissible content $m = \gcd(a, 2b, c)$, and every properly equivalent pair $(f, g)$, every norm-minimizing Pell exponent $e \in \mathbb{Z}$ for $U_f^e M_0$ satisfies $|e| \le 2$, with strict outward increase past $2$ and attainment already for primitive forms ($m = 1$, e.g. $D = 3$).
2. **Exact finite integer decision criterion:** After listing the signed reduced periods of lengths $n$, an explicit integer matrix table decides in $O(\sum n^2)$ operations whether $(D, m)$ strictly forces $|e| = 2$, attains $|e| = 2$ only in a tie, or universally satisfies $|e| \le 1$.
3. **Invariants and norm separation:** The classification depends only on $\Delta = 4D/m^2$ and not solely on the fundamental unit $\varepsilon$ (comparing $(2,1)$ vs $(8,1)$, both with $\varepsilon = 3+2\sqrt{2}$); every admissible $(D,m)$ with $u'=1$ forces $|e|=2$; and $(87,1)$ and $(150,1)$ separate all three norms.

## Verification Scope

All theorems are proved analytically in full in `paper/gauss.pdf`. In addition, the primitive sharpness witness at $D = 3, m = 1$ (showing $e = -2$ is the unique global minimizer over all $e \in \mathbb{Z}$ simultaneously in all three norms) is formally verified in unmodified stock Lean `4.33.1` (`lean/GaussTwo.lean` and `lean/RefereeIndependentCheck.lean`), and the Python scripts in `code/` cross-check the finite decision table across 180 discriminants.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, computational verification, drafting, and Lean 4 formalization of the sharpness witness. The unmodified Lean 4.33.1 kernel independently checked `GaussTwo.sharp` using only `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean files and scripts.
