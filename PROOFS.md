# Proof guide

The numbering refers to [Hu and Ivaki, *Capillary L<sub>p</sub>-curvature problem*](https://doi.org/10.1515/acv-2026-0021). The project uses the capillary geometry and analytic results in the pinned [CapillaryLp library](https://github.com/mohammadivaki/capillary-lp-christoffel-minkowski/tree/f17797926fac88e2a7700a87b50fe28fe850b48a).

## The two equations

Theorem 1.1 prescribes a symmetric function of the principal **curvatures**. Theorem 3.3 concerns a symmetric function of the principal **radii**. If $r_1,\dots,r_n$ are the radii, then

$$
S_k=\sigma_k(r_1^{-1},\dots,r_n^{-1})
=\frac{\sigma_{n-k}(r)}{\sigma_n(r)}.
$$

Thus (1.1) takes the form $\sigma_n/\sigma_{n-k}=s^{p-1}\phi$. In (3.9) the left hand side is $\sigma_k$. [Equation.lean](CapillaryCurvature/Equation.lean) keeps track of the binomial coefficient when expressing these operators in terms of normalized mixed discriminants. [Surface.lean](CapillaryCurvature/Surface.lean) identifies the first equation with the geometric prescription at each point of the translated cap.

For acute angles we use the normal $(x,1)/w(x)$, where $w(x)=\sqrt{1+|x|^2}$ and $|x|\leq\tan\theta$. In these coordinates the affine lift of $s$ is $v=ws$. The matrices of the round metric and of $\nabla^2s+sg$ are $w^{-1}D^2w$ and $w^{-1}D^2v$. The conormal equation becomes $Dv(x)[x]=v(x)$ on the rim. [Spherical.lean](CapillaryCurvature/Spherical.lean) states the estimates in $s$ with the differential equation on the open cap and $\nabla_\mu s=\cot\theta\,s$ on the rim.

## Lemma 3.1

Write $u=s/\ell$. The auxiliary function in (3.1) is

$$
\Psi=\ell^{2-\gamma}\frac{|\nabla u|^2}{u^\gamma}.
$$

1. [Boundary.lean](CapillaryCurvature/Boundary.lean) differentiates the Neumann condition for $u$ along the rim. At a positive boundary maximum, the outward conormal derivative of $\log\Psi$ would have to be nonnegative. It equals $-\gamma\cot\theta<0$.
2. [InteriorGeometry.lean](CapillaryCurvature/InteriorGeometry.lean) proves the first and second derivative tests for $\log\Psi$. [InteriorTensor.lean](CapillaryCurvature/InteriorTensor.lean) differentiates the identity (3.8) for the spherical tensor. [PrincipalFrame.lean](CapillaryCurvature/PrincipalFrame.lean) constructs an orthonormal frame of principal directions.
3. [GeneralLinearized.lean](CapillaryCurvature/GeneralLinearized.lean) uses homogeneity and the differentiated equation. [GeneralRadii.lean](CapillaryCurvature/GeneralRadii.lean) identifies the invariant function of two positive definite matrices with a symmetric function of the radii in that frame. The two applications use [Linearized.lean](CapillaryCurvature/Linearized.lean) and [Radii.lean](CapillaryCurvature/Radii.lean).
4. [Interior.lean](CapillaryCurvature/Interior.lean) contracts the inequalities with the nonnegative linearization and applies the Cauchy–Schwarz inequality. [Absorption.lean](CapillaryCurvature/Absorption.lean) completes the square. For large $|\nabla\log u|$, the coefficients are small perturbations of those in a strictly positive inequality. Compactness makes the threshold uniform. [GradientProduct.lean](CapillaryCurvature/GradientProduct.lean) returns to $s$.

## Lemma 3.2 and Theorem 3.3

At the rim let $X$ be the common point of the hypersurface and its base with horizontal outer normal $v$. The ordinary support function $h$ of the base satisfies $s=\sin\theta\,h$ there. Thus

$$
|\widehat\nabla h|^2=|X|^2-h^2\leq |X|^2-s^2=|\nabla s|^2.
$$

[WideBase.lean](CapillaryCurvature/WideBase.lean) proves this comparison on the actual horizontal face for $0<\theta<\pi$. [Base.lean](CapillaryCurvature/Base.lean) proves its acute-angle form in the coordinates used by both subsequent estimates. [BaseRatio.lean](CapillaryCurvature/BaseRatio.lean) compares the inradius and circumradius directly. [BoundsGeometry.lean](CapillaryCurvature/BoundsGeometry.lean) controls the height and the maximum of the support by the base. [Bounds.lean](CapillaryCurvature/Bounds.lean) uses (3.9) to bound the support on both sides. [Theorem33.lean](CapillaryCurvature/Theorem33.lean) supplies the gradient bound from Lemma 3.1.

## Theorem 1.1

The paragraph on page 5 invokes the estimates of [Mei, Wang and Weng](https://arxiv.org/pdf/2512.16686), higher regularity, the Li–Liu–Nguyen degree and the rigidity theorem of Gao and Li. The Lean proof establishes the required estimates and the model case of rigidity. It uses the linear elliptic estimates and degree theory from the companion library. The following steps describe the implementation and the choices made in expanding that paragraph.

1. **Path of data.** [ModelData.lean](CapillaryCurvature/ModelData.lean) and [Path.lean](CapillaryCurvature/Path.lean) use
   $$\phi_t=(1-t)\left(\binom{n}{k}\ell^{p-1}\right)^{-1}+t\phi,\qquad 0\leq t\leq1.$$
   At $t=0$ the support of the spherical cap is $\ell$. The parameter in the degree construction is $q=1+t$. The exponent $p$ stays fixed.
2. **Bounds for the support.** [Apriori.lean](CapillaryCurvature/Apriori.lean) takes $\gamma=(p-1)/k$ in the uniform version of Lemma 3.1. The proof uses the paper's estimate on the base in [Lemma 3.2](CapillaryCurvature/Base.lean), comparison with dilates of the model in [AprioriContact.lean](CapillaryCurvature/AprioriContact.lean), and a [radial estimate](CapillaryCurvature/AprioriSupport.lean) at the pole. This proves the bounds directly for the curvature quotient. Theorem 3.3 concerns a different equation.
3. **Principal radii.** [TraceInterior.lean](CapillaryCurvature/TraceInterior.lean) and [TraceBoundary.lean](CapillaryCurvature/TraceBoundary.lean) estimate the sum of the radii at an interior or boundary maximum. [AprioriRadius.lean](CapillaryCurvature/AprioriRadius.lean) bounds the smallest radius from below by the equation. [TraceBounds.lean](CapillaryCurvature/TraceBounds.lean) collects the estimates along the path.
4. **Regularity.** [Convex.lean](CapillaryCurvature/Convex.lean) proves the supporting-plane inequality for the reciprocal quotient. [EKEstimate.lean](CapillaryCurvature/EKEstimate.lean) uses reflection across the rim and the Evans–Krylov oscillation estimate. [Higher.lean](CapillaryCurvature/Higher.lean) starts with the resulting Hölder exponent for the Hessian and obtains the higher estimates in the space used for the degree. [Regularity.lean](CapillaryCurvature/Regularity.lean) proves that a solution in the initial space has a smooth representative up to the rim.
5. **Uniqueness and linearization at the cap.** [Model.lean](CapillaryCurvature/Model.lean) combines the capillary Minkowski identities and [Maclaurin's inequalities](CapillaryCurvature/ModelInequality.lean) to prove uniqueness at $t=0$. [StartIso.lean](CapillaryCurvature/StartIso.lean) identifies the linearization there with a rescaling of the invertible model operator on even functions.
6. **Degree.** [Normalize.lean](CapillaryCurvature/Normalize.lean) divides the determinant residual by the complementary symmetric function, with a constant normalization. [Margin.lean](CapillaryCurvature/Margin.lean) places all solutions strictly inside a common open set. [Frozen.lean](CapillaryCurvature/Frozen.lean) constructs the shifted linear operators. [Compact.lean](CapillaryCurvature/Compact.lean) verifies compactness after the fourth-order terms cancel. [Degree.lean](CapillaryCurvature/Degree.lean) proves that the initial degree is nonzero and obtains a zero at the other endpoint.
7. **Hypersurface.** [Theorem11.lean](CapillaryCurvature/Theorem11.lean) pulls back the prescribed function and applies [Continuation.lean](CapillaryCurvature/Continuation.lean). [Surface.lean](CapillaryCurvature/Surface.lean) constructs the hypersurface and evaluates the elementary symmetric function of its principal curvatures.

[Verify.lean](Verify.lean) follows the proof terms from Theorem 1.1 to the estimates, rigidity, invertibility and degree calculation. It also checks the proofs of the two lemmas and Theorem 3.3.
