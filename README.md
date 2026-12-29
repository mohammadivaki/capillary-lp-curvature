# Capillary L<sub>p</sub>-curvature problem

Lean 4 formalization of [*Capillary L<sub>p</sub>-curvature problem*](https://doi.org/10.1515/acv-2026-0021) by Yingxiang Hu and Mohammad N. Ivaki, *Advances in Calculus of Variations* (2026).

[Theorem 1.1](CapillaryCurvature/Theorem11.lean#L28) · [Proof guide](PROOFS.md) · [Formalization Notes](#formalization-notes) · [Verification](VERIFICATION.txt)

## Source Correspondence

The numbering follows the seven-page published article. The declarations belong to the namespace `CapillaryCurvature`.

| Paper | Lean declaration | Subject |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](CapillaryCurvature/Theorem11.lean#L28) | Existence of a capillary hypersurface satisfying (1.1) |
| §2 | [`DataOnCap`, `GeometricSolution`](CapillaryCurvature/Surface.lean) | Translated Gauss map, evenness and principal curvatures |
| Lemma 3.1 | [`lemma_3_1_cap`](CapillaryCurvature/Spherical.lean#L86), [`lemma_3_1_general`](CapillaryCurvature/General.lean#L16) | Weighted gradient estimate for homogeneous elliptic curvature functions |
| Lemma 3.1 | [`lemma_3_1_uniform`, `lemma_3_1`](CapillaryCurvature/MainLemma.lean) | Uniform estimate and its specialization to the curvature quotient |
| Lemma 3.2 | [`lemma_3_2_all_angles`](CapillaryCurvature/WideBase.lean#L54), [`lemma_3_2`](CapillaryCurvature/Base.lean#L85) | Gradient estimate on the base for $0<\theta<\pi$ and its acute-angle form |
| Theorem 3.3 | [`theorem_3_3_cap`](CapillaryCurvature/Spherical.lean#L101), [`theorem_3_3`](CapillaryCurvature/Theorem33.lean#L14) | Two-sided support bounds for (3.9) |

## Formalization Notes

**Lemma 3.1, estimate (3.3).** The term *curvature function* implicitly includes ellipticity.

## Build and Verification

Use Lean `v4.37.0` as specified in [lean-toolchain](lean-toolchain). The [manifest](lake-manifest.json) pins the [companion capillary library](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a) and its dependencies.

```sh
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

[Verify.lean](Verify.lean) checks every project declaration, including private declarations, and traces the dependencies of the proofs. [Replay.lean](Replay.lean) rechecks project declarations in Lean's kernel over the imported libraries. The [verification record](VERIFICATION.txt) includes the axiom reports.

## Source and Attribution

© 2026 Yingxiang Hu and Mohammad N. Ivaki. The [article](https://doi.org/10.1515/acv-2026-0021) is published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean formalization and accompanying explanations are an adaptation prepared with AI assistance. The [companion library](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a) supplies the capillary geometry, analytic estimates and degree theory. Its [credits](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/blob/f17797926fac88e2a7700a87b50fe28fe850b48a/README.md#source--attribution) describe the contributions from Mathlib, PaperLib and related projects.
