# Formalization of `doi:10.1515/acv-2026-0021`

> **Version formalized** · The [published journal article](https://doi.org/10.1515/acv-2026-0021) (2026), pp. 699–705. The numbering follows this edition.

Lean 4 (`v4.37.0`) formalization of *Capillary L<sub>p</sub>-curvature problem* by Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Capillary L<sub>p</sub>-curvature problem*
- **Authors** · Yingxiang Hu and Mohammad N. Ivaki
- **Source** · *Advances in Calculus of Variations* **19** (2026), 699–705 · [DOI 10.1515/acv-2026-0021](https://doi.org/10.1515/acv-2026-0021)
- **Copyright of the journal article** · © 2026 Yingxiang Hu and Mohammad N. Ivaki.
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Adaptation** · The Lean proofs and this guide were prepared with AI assistance. The formalization uses the capillary geometry, analytic estimates and degree theory in [Capillary L<sub>p</sub>-Christoffel–Minkowski problem](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a).
- **Formalization license** · The project has no repository-wide license. The [companion library’s credits](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/blob/f17797926fac88e2a7700a87b50fe28fe850b48a/README.md#source--attribution) describe the contributions from Mathlib, PaperLib and TauCeti.

## Architecture

- [**Theorem 1.1**](CapillaryCurvature/Theorem11.lean#L28) gives a smooth, even, strictly convex capillary hypersurface satisfying (1.1). The equation prescribes an elementary symmetric function of the principal curvatures.
- [**Lemma 3.1**](CapillaryCurvature/Spherical.lean#L86) gives the weighted gradient estimate on the cap. [**Lemma 3.2**](CapillaryCurvature/WideBase.lean#L54) compares the gradient of the support function of the base with that of the hypersurface.
- [**Theorem 3.3**](CapillaryCurvature/Spherical.lean#L101) gives upper and lower bounds for the support function in (3.9). Here the elementary symmetric function is evaluated on the principal radii.

[CapillaryCurvature.lean](CapillaryCurvature.lean) imports the project. The [proof guide](PROOFS.md) explains the two equations, the estimates and the degree argument.

## Source Correspondence

The declarations below belong to the namespace `CapillaryCurvature`.

<details>
<summary>§§1–2 · The capillary curvature problem and the translated Gauss map</summary>

- [Theorem 1.1](CapillaryCurvature/Theorem11.lean#L28) · `theorem_1_1` obtains the hypersurface from the [solution in the affine chart](CapillaryCurvature/Theorem11.lean#L16).
- [`DataOnCap`](CapillaryCurvature/Surface.lean#L20) · Smoothness, positivity and evenness of the datum on the translated cap.
- [`GeometricSolution`](CapillaryCurvature/Surface.lean#L44) · The translated Gauss map and the [prescribed elementary symmetric function](CapillaryCurvature/Surface.lean#L38) of the principal curvatures.

</details>

<details>
<summary>§3 · Gradient estimates, support bounds and the proof of Theorem 1.1</summary>

- Lemma 3.1 · [`lemma_3_1_cap`](CapillaryCurvature/Spherical.lean#L86) and [`lemma_3_1_general`](CapillaryCurvature/General.lean#L16) give the weighted gradient estimate for homogeneous elliptic curvature functions. [`lemma_3_1_uniform`](CapillaryCurvature/MainLemma.lean#L71) gives the uniform estimate and [`lemma_3_1`](CapillaryCurvature/MainLemma.lean#L96) specializes it to the curvature quotient.
- Lemma 3.2 · [`lemma_3_2_all_angles`](CapillaryCurvature/WideBase.lean#L54) proves the comparison on the base for $0<\theta<\pi$. [`lemma_3_2`](CapillaryCurvature/Base.lean#L85) gives its acute-angle form.
- Theorem 3.3 · [`theorem_3_3_cap`](CapillaryCurvature/Spherical.lean#L101) and [`theorem_3_3`](CapillaryCurvature/Theorem33.lean#L14) give the two-sided bounds for (3.9) on the spherical cap and in the affine chart.
- Proof of Theorem 1.1 · [Uniqueness at the initial cap](CapillaryCurvature/Model.lean#L18) and [invertibility of the linearization](CapillaryCurvature/StartIso.lean#L75) give a [nonzero initial degree](CapillaryCurvature/Degree.lean#L63). The [continuation argument](CapillaryCurvature/Continuation.lean#L26) yields a solution at the other endpoint.

</details>

## Formalization Notes

**Lemma 3.1, estimate (3.3).** The term *curvature function* implicitly includes ellipticity.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build CapillaryCurvature`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and its dependencies. [Verify.lean](Verify.lean) checks all 1,215 declaration entries, including 951 theorems in 120 modules, and traces 46 dependencies across six proofs. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks 1,199 distinct declarations in the Lean kernel. The remaining entries consist of 14 identical repetitions and two declarations identical to external imports. See the [verification transcript](VERIFICATION.txt) and [checksums](SHA256SUMS).

<details>
<summary>Inspect the main results in Lean</summary>

`import CapillaryCurvature`<br>
`open CapillaryCurvature`<br>
`#check theorem_1_1`<br>
`#check lemma_3_1_cap`<br>
`#check lemma_3_1_general`<br>
`#check lemma_3_1_uniform`<br>
`#check lemma_3_1`<br>
`#check lemma_3_2_all_angles`<br>
`#check lemma_3_2`<br>
`#check theorem_3_3_cap`<br>
`#check theorem_3_3`<br>
`#print axioms theorem_1_1`<br>
`#print axioms theorem_3_3_cap`

</details>
