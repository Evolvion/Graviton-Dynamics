# Graviton Relative Entropy and the Reconstruction of Gravitational Self-Interaction

**Jan Vorel · Paper I · 30 December 2026**

[Read the paper](Graviton-Dynamics.pdf) · [Explore the interactive guide](index.html) · [TeX source](paper/article.tex) · [Python checks](verify.py) · [Lean proofs](lean/GravitonDynamics.lean)

**Which interaction law governs two waves when they cross?** Hold the ball and observer fixed. Compute the free relative entropy of the known incident fields, then measure how the area changes when the sign of one wave is reversed. For the chosen standing wave the initial magnetic field vanishes, so the signed difference isolates the quadratic source.

**What is assumed?** We take Einstein’s linearized equation and the free graviton theory as inputs. We assume local covariant metric equations admitting perturbative extensions about four-dimensional Minkowski space. In Einstein vacuum the coherent relative entropy $S_R$ and stationary area deficit $D_R$ at fixed proper volume obey $S_R\le D_R\le 4S_R/3$ at quadratic order. Signed responses reconstruct the quadratic source even when the lower bound fails. To select the Einstein source from inequalities, we impose $S_R\le D_R$ as an independent physical input.

The linearized operator must agree with Einstein’s on every metric variation. Adding a scalar-curvature-squared or Weyl-squared term changes that operator in the prescribed metric. A cubic Weyl interaction can arise in the low-energy expansion after integrating out a massive scalar. Sections 2.3 and 3.2 explain the scope of these statements.

**Which derivatives count?** A quadratic term $\partial^i h\,\partial^j h$ has total degree $i+j$. The main class includes both $(4,4)$ and $(5,3)$. The latter supplies an additional complex coefficient $U_1$. With at most four derivatives on each metric factor, $U_1=0$.

| Bound on the quadratic correction | Signed readings for the full source | Fixed inequality tests for the even sector |
|---|---:|---:|
| At most eight derivatives in total | 8 | 5 |
| At most four on each metric factor | 6 | 4 |

Each signed reading uses two preparations. Each fixed test asks whether one prepared field satisfies the inequality. A sufficiently weak odd correction can evade any finite list of fixed tests.

## Reading guide

| Question | Result | Paper |
|---|---|---|
| Which interactions survive a quadratic change of metric? | Two signed responses at a right angle recover the cubic Weyl couplings. A superposition at $\omega$ and $2\omega$ cancels $U_1$. | [Theorem 2](Graviton-Dynamics.pdf#page=4) |
| What fixes the full source in a specified metric? | Eight readings at one oblique crossing, for example 60°. The two helicities let us recover two affine functions, each from two samples. | [Theorem 3](Graviton-Dynamics.pdf#page=6) |
| Why does a fifth inequality matter? | Some nonzero even corrections pass the first four tests strictly. A fifth standing-wave preparation makes a positive weighted sum of the five gaps vanish. | [Proposition 4 and proof](Graviton-Dynamics.pdf#page=8) |
| What changes in an open frequency band? | Arbitrarily long finite sums on two axes can approximate higher frequencies locally. The construction has no uniform cost or derivative-error bound. | [Theorem 5](Graviton-Dynamics.pdf#page=8) |
| What can a static multipole detect? | A sharp disk constrains two scaled responses. Degrees three and four recover $V_0,V_1$. Time-dependent data still have to supply $U_0,U_1$. | [Theorem 7](Graviton-Dynamics.pdf#page=9) · [Static proof](paper/multipoles.tex) |
| How does the geometric prescription matter? | Wald entropy at fixed generalized volume changes the source selected by the comparison. | [Theorem 8](Graviton-Dynamics.pdf#page=10) |

Open **index.html** locally in a browser with JavaScript enabled. Both experiments work offline. Choose **Reverse wave** to change the sign of the interference term while keeping the magnetic cost fixed. Next try **Find minimum** on the odd octupole. Vary the even response and see when the point enters the allowed disk. The angle in this experiment changes the incident tidal fields. The observer stays at rest.

The static factor $A_{22}=4{,}060{,}800$ and the 16-mode value $c_4\simeq3{,}121{,}664.46$ describe different data families. An angular cutoff yields an inverse fourth-power estimate within the truncated model. A physical EFT bound would also require control of the Fourier content and omitted operators. The comparison with Camanho, Edelstein, Maldacena and Zhiboedov in Section 6 is conditional.

### How Paper II uses the comparison

Paper II, *Reconstructing graviton relative entropy from the areas of spacelike balls* (`Graviton-Reconstruction`), assumes Einstein vacuum through quadratic order. It fixes a single unknown wave and varies the observer to recover its entropy. The present paper leaves the quadratic source free and computes the entropy independently from the preparations. Each paper derives the four-dimensional comparison it uses. Section 8 explains why imposing the same lower bound in higher dimensions would rule out Einstein waves.

## Reproduce the calculations

Run from the repository root with Python 3.10 or later. The program uses only the standard library and takes no input files.

~~~sh
python3 -B verify.py
~~~

- Exact polynomial checks cover the electric and magnetic radial identities, completion of the boundary square, sharp factors, static entropy, both weighted Laplacians and the angular identity. Cartesian harmonic Hessians test each source term at degrees 2 through 7. An independent sectoral harmonic check runs through degree 32.
- Rational arithmetic derives the four normalized rows, their determinant, the counterexample and the fifth test’s balance relation. A separate Cartesian calculation evaluates the five fields and the two-frequency cancellation directly from the electric tensor and its curl. For the six- and eight-reading matrices it compares every entry of the phase formulas with Cartesian contractions at 30°, 60°, 75° and 90°, including the odd responses.
- Table I starts from the specified frequencies, directions and polarizations. The code differentiates the Legendre recurrence, integrates the radial power series and applies Cholesky reduction and Jacobi diagonalization. It runs both triples of working digits, maximum degree and radial terms, $(60,18,17)$ and $(80,26,24)$. The printed values are used only for the final rounding checks. The sufficient bounds in column four round upward.

The table reports numerical estimates. The agreement between runs checks stability at the displayed precision. It supplies no rigorous error enclosure.

## Check the Lean module

The [manifest](lean/lake-manifest.json) pins Mathlib and its dependencies. Use Git and elan. The first run needs access to the pinned dependencies and their compiled cache.

~~~sh
cd lean
lake exe cache get
lake build
~~~

| Lean declarations | Scope |
|---|---|
| `comparison` | Sharp comparison given the remainder bounds |
| `twoFrequencies` | Cancellation of the extra metric coefficient in each real component |
| `fourTests`, `fiveTests` | The four- and five-test implications given the reduced rows and the relation between unscaled gaps |
| `fixedInsufficient`, `threeInsufficient`, `fourInsufficient`, `finiteOdd` | Minimality in both even sectors and the finite-list parity obstruction |
| `slopeZero`, `affinePair`, `oblique`, `obliqueEight` | Two-sided positivity and injectivity of the six- and eight-reading maps after combining phases |
| `staticRatio`, `disk`, `staticInversion` | Ratio after radial integration, sharp unit-circle criterion and inversion at degrees three and four |

The module assumes the reduced expressions. The field equations, packet extension, modular energy, harmonic reductions and general analytic arguments are in the manuscript.

## Build the paper

Install [Tectonic](https://tectonic-typesetting.github.io/). The build uses REVTeX 4.2, the inline bibliography and the vector figure in the source. It checks cross-references, numbering, bibliography coverage and typesetting overflow in an isolated directory.

~~~sh
python3 -B build.py
python3 -B build.py --offline --check
~~~

The second command requires cached TeX resources. A byte comparison is sensitive to the engine, fonts and platform.

## Citation and scope of the license

Use [BibTeX](CITATION.bib) for the paper and [CFF](CITATION.cff) for the companion files. Record the Git revision when referring to a calculation.

The build script adapts the companion paper's build tooling. The [MIT license](LICENSE-Tools.txt) covers the Python tools, Lean code and interactive guide. The manuscript, its TeX source and the paper PDF are excluded from that software license.
