# Citation check, group C-numerics

Held copies:
- collatz1960numerical: Collatz, The Numerical Treatment of Differential Equations (English translation of the 1960 book), full volume with an OCR text layer. Page Offset -16 is correct (pdf 558 = printed 542, pdf 402 = printed 386). I read the page images for pp. 386 and 542.
- lindgren2011explicit: journal version, JRSS B 73(4), 423-498 (with the discussion). Page offset 422 (printed = pdf + 422), correct.
- lindgren2022spde: arXiv 2111.01084 (preprint pagination, 26 pp. plus references), not the Spatial Statistics 50 (2022) 100599 version of record, which the .bib cites.
- hanke1998nonstationary: journal version, JOTA 98(1), 37-53. Printed pages match pdf + 36. The OCR drops equations, so I read the image of p. 38.
- radmoser2000scale: J. Vis. Commun. Image Represent. 11 (2000) 96-114. Offset 95, correct.
- farbman2008edge: ACM TOG 27(3). The held PDF is indexed 1..8 (offset 0). The paper's "p. 67:4" is the 4th page of the article, i.e. pdf 4.
- farbman2011convolution: ACM TOG 30(6), Art. 175. Offset 0; pdf 3 is the cited page 3.
- demmel1999supernodal: SIMAX 20(4); offset 719, correct.
- peaceman1955numerical: J. SIAM 3(1) 28-41. Offset 27, correct.
- gourlay1985implicit: Image and Vision Computing 3(1) 15-23. Offset 14, correct. I read the images of pp. 17 and 18.
- cai1989small: IJCAI-89 paper, printed pp. 1585-1590, held as a 6-page PDF (pdf 1 = printed 1585). The library has no Page Offset set, so `library page cai1989small --printed 1586` fails. The correct mapping is printed = pdf + 1584, or call `--printed 2`. I read the image of p. 1586.
- weickert1998anisotropic: the book. The library's offset is -12 with drift. Printed pp. 103, 107 and 108 resolved to the right content.
- ries1983note: Linear Algebra Appl. 49 (1983) 1-26, offset 0, correct.
- herrmann2020multilevel: M3AS 30 (2020) 181-223. Offset 180, correct.

| id | where | key | locator | verdict | evidence (what the source says there, with printed page) | fix |
|----|-------|-----|---------|---------|-----------------------------------------------------------|-----|
| K005 | 01-introduction.tex:31 | lindgren2011explicit | none | OK | Eq. (2), p. 426: a GF with Matérn covariance solves (κ²−Δ)^{α/2}x = W (white noise), α = ν + d/2. p. 425 intro says the same in words. Attribution is right. | Optional: `\cite[p.~426, (2)]` |
| K007 | 01-introduction.tex:79 | collatz1960numerical | none | OK | Ch. V §2.5, pp. 384-386: the Mehrstellenverfahren (Hermitian formulae that also act on the right-hand side). p. 386 uses the four neighbours Σu_b, the four diagonal points Σu_c, and r_b terms. Table VI, p. 542, gives the five-point stencil and the nine-point stencil 40u−8Σb−2Σc with ∇²u on the right-hand side. | Optional: `\cite[pp.~384--386, Table~VI p.~542]{collatz1960numerical}` |
| K010 | 01-introduction.tex:162 | lindgren2011explicit | none | OK | pp. 423-424: GMRFs give sparse precision matrices, with numerical factorization by sparse matrix algorithms. p. 434: a graph-partition ordering makes the Cholesky factor of the precision matrix sparse. | Optional: `[pp.~424, 434]` |
| K011 | 01-introduction.tex:163 | hanke1998nonstationary | none | OK | p. 38: the nonstationary iterated Tikhonov method (T*T+a_nI)x_n = a_nx_{n-1}+T*y, eq. (4), with geometric choice a_n = a q^{n-1}, 0<q<1. The parameters shrink geometrically, so the implicit step sizes 1/a_n grow geometrically. | Optional: `[pp.~38--39, 49]` as in K084 |
| K012 | 01-introduction.tex:164 | radmoser2000scale | none | OK | p. 98: "interpret the regularization parameter as a diffusion time" (a single implicit time step). p. 102: nonstationary iteration with diffusion times t_k = Σh_i. | Optional: `[pp.~98, 102]` |
| K013 | 01-introduction.tex:165 | farbman2008edge | none | OK | p. 67:4: eqs. (13)-(14), the WLS coarsening sequence with λ multiplied by a factor c at each level. | Optional: `[(14), p.~67:4]` |
| K014 | 01-introduction.tex:166 | collatz1960numerical | none | OK | As K007. The nine-point stencil 20u−4Σb−Σc is the left side of Collatz's Mehrstellen formula (p. 386, Table VI p. 542, example p. 387: 40a−8(...)−2(...)). It appears there beside the right-hand-side smoothing, and the paper treats the two separately. | Optional locator as K007 |
| K038 | 02-theory.tex:409 | lindgren2011explicit | none | OK | Eq. (2), p. 426: (κ²−Δ)^{α/2}x = W, with ν = α−d/2 > 0. With γ = α and t = 1/κ this gives the paper's "smoothness γ−d/2" and "γ > d/2". | Optional: `[p.~426, (2)]` |
| K044 | 02-theory.tex:518 | collatz1960numerical | none | OK | As K007 (Mehrstellenverfahren, pp. 384-387; Table VI p. 542). | Optional locator as K007 |
| K057 | 03-helmholtz.tex:16 | collatz1960numerical | none | OK | The Mehrstellenverfahren of §V.2.5 (p. 384) is a Hermitian, compact formula using the right-hand side ("also acts on the right-hand side"). Table VI, p. 542: the local error is O(h⁶) for the stencil with ∇²u terms, i.e. fourth order. | Optional: `[§V.2.5, pp.~384--386; Table~VI, p.~542]` |
| K058 | 03-helmholtz.tex:44 | collatz1960numerical | none | OK | The nine-point stencil with diagonal neighbours Σu_c is on p. 386. The special formula 20u−4Σb−Σc+6h²∇²u−(h⁴/2)∇⁴u = O(h⁶) is in the footnote there, and the 40/−8/−2 equations are on p. 387. | Optional: `[p.~386, Table~VI p.~542]` |
| K061 | 03-helmholtz.tex:657 | collatz1960numerical | none | OK | Same as K057. The Table VI row "8h²∇²u_{0,0} + h²Σ∇²u_b + 40u_{0,0} − 8Σu_b − 2Σu_c = 0 + …" is the nine-point operator with the five-point-averaged right-hand side. Its error term is h⁶/60·(3ζ₀,₆ − 5ζ₂,₄). | Optional: `[p.~542, Table~VI]` |
| K070 | 04-computation.tex:174 | demmel1999supernodal | none | OK | p. 722 introduces the code SuperLU (supernodal unsymmetric LU). p. 738 describes the column minimum-degree ordering of AᵀA. The fill counts (98, 149, 175 per unknown) are the paper's own measurements. The citation is an attribution of the code, which is appropriate. | none |
| K071 | 04-computation.tex:186 | lindgren2011explicit | p.~434 | MINOR | p. 434 (§4): the nodes are ordered by dividing the Markov graph recursively into conditionally independent sets (Karypis and Kumar 1999), which "helps to make the Cholesky factor of the precision matrix sparse". The words "nested dissection" do not appear in the paper. The sparse Cholesky step is described on pp. 423-424. | Cite `[pp.~424, 434]`, or say "a recursive graph-partitioning ordering" |
| K072 | 04-computation.tex:187 | lindgren2011explicit | p.~488 | OK | p. 488 (Discussion, first lines): the posterior mean "can be approximated in linear time by using multigrid methods". This is a discussant's remark, not the authors', but "the discussion of that paper" says so. | none |
| K073 | 04-computation.tex:188 | lindgren2022spde | p.~26 | MINOR | p. 26 (§8 Discussion): "multigrid methods and parallel solvers ... even larger problems than can be solved with the current direct Cholesky methods". Both solvers are named. The page is the arXiv pagination, while the .bib entry is the journal article (Spatial Statistics 50, 100599, no page range). | Cite as `[§8, p.~26 of arXiv:2111.01084]`, or give the section only; or add the arXiv number to the .bib entry |
| K074 | 04-computation.tex:189 | peaceman1955numerical | pp.~28, 35 | MINOR | p. 28 (intro): an alternating-direction implicit procedure with line-by-line solution of small (tridiagonal) systems. p. 35: stability of the two-step alternation (eq. 37) and the work count of 9N operations per line. The two difference equations (27)-(28) are on pp. 33-34; p. 33 is headed "Alternating-direction implicit method". | `pp.~28, 33--35` (or `pp.~33--35, (27)--(28)`) |
| K075 | 04-computation.tex:191 | gourlay1985implicit | (9), p.~18 | OK | Eq. (9a,b), p. 18: (1+βδᵢ²)h = (1+αδⱼ²)f, then (1+βδⱼ²)g = (1+αδᵢ²)h, "known as a locally one-dimensional splitting or factorization". Eqs. (10) are the alternating-direction version. | none |
| K076 | 04-computation.tex:191 | cai1989small | (6)--(7), p.~1586 | OK | Eqs. (6.x), (6.y), (7.x), (7.y), p. 1586: the implicit scheme splits into an x half-step and a y half-step, each a tridiagonal solve with A = tridiag(−β, α, −β), α = 1+2β, β = bτ/h². | none (held-copy note above: set Page Offset 1584 in the library) |
| K077 | 04-computation.tex:193 | weickert1998anisotropic | (4.18) and Thm.~9, pp.~107--108 | OK | Eq. (4.18), p. 107: the AOS scheme u^{k+1} = (1/m) Σₗ (I−αmτAₗ)⁻¹(I+(1−α)mτAₗ)u^k, which averages the one-dimensional solves. Theorem 9, p. 108: scale-space properties of AOS schemes. | none |
| K078 | 04-computation.tex:196 | ries1983note | pp.~1--2 | OK | p. 1 abstract: MGR methods with intermediate grids. p. 2: TR-related MGR methods use a rotated grid of mesh size between h and 2h (the √2h grid). The model problems are the discrete Poisson and Helmholtz equations, 5- or 9-point. | none |
| K079 | 04-computation.tex:198 | lindgren2022spde | p.~14 | MINOR | §4.1, p. 14: Bonito-Pasciak quadrature of the fractional inverse as a sum of shifted resolvents (Id + e^{2ℓk}L_h)⁻¹ (sinc-Galerkin), and the rational approximation p_ℓ(L_h)⁻¹p_r(L_h). This supports the claim. The pagination is the arXiv one (see K073). | Add "§4.1" or the arXiv note |
| K080 | 04-computation.tex:198 | herrmann2020multilevel | p.~189 | OK | §2.2.1, p. 189: the Balakrishnan representation A⁻ᵝ = c_β∫…(A+tI)⁻¹dt, with a sinc quadrature Q_K(A) = c_βδy Σ ε_k^{2β}(ε_k²A+I)⁻¹, eqs. (2.7)-(2.9). | none |
| K081 | 04-computation.tex:200 | farbman2011convolution | p.~3 | OK | p. 3: the multiscale scheme with small, numerically optimized filters h₁, h₂, g on a subsampled hierarchy, in O(n) time, to approximate convolutions with large kernels. Green's functions and the Poisson equation are in the abstract and keywords on p. 1. | none |
| K083 | 04-computation.tex:206 | weickert1998anisotropic | p.~103 | OK | p. 103, §4.4 and Thm. 8: α-semi-implicit schemes (u^{k+1}−u^k)/τ = A(αu^{k+1}+(1−α)u^k), eq. (4.9). α = 1 is backward Euler and unconditionally satisfies (D1)-(D6). | none |
| K084 | 04-computation.tex:208 | hanke1998nonstationary | pp.~38--39, 49 | OK | p. 38: the nonstationary iteration (4) with the geometric choice a_n = a q^{n-1}, 0<q<1. p. 39: the iteration x_n defined for a sequence {a_n}. p. 49 §4: the geometric example, with linear convergence. The sentence "step sizes growing geometrically" matches this, since the step is 1/a_n. | none |
| K085 | 04-computation.tex:209 | radmoser2000scale | pp.~98, 102--105 | OK | p. 98: the regularization parameter is read as a diffusion time (a single implicit step). p. 102: nonstationary iteration with h_k, diffusion times t_k = Σh_i, t_k−t_{k−1} = h_k. pp. 104-105: the scale-space properties and the dependence on H. | none |
| K086 | 04-computation.tex:210 | farbman2008edge | (14), p.~67:4 | OK | Eq. (14), p. 67:4: u_{i+1} = F_{c^iλ}(u_i), the operator applied iteratively with λ increased by a factor c at each level (the multi-scale WLS decomposition). No downsampling. | none |
| K140 | 06-discussion.tex:125 | hanke1998nonstationary | pp.~38--39, 49 | OK | As K084. | none |
| K141 | 06-discussion.tex:126 | farbman2008edge | (14), p.~67:4 | OK | As K086. | none |
| K142 | 06-discussion.tex:127 | lindgren2011explicit | p.~434 | MINOR | As K071: p. 434 says the recursive graph-partition ordering helps keep the Cholesky factor sparse. The solvers (sparse Cholesky) are described on pp. 423-424. | `[pp.~424, 434]` |
| K144 | 06-discussion.tex:131 | collatz1960numerical | none | OK | As K007, K014: Collatz's nine-point formula is on p. 386, with the Mehrstellen formulation in Table VI, p. 542. | Optional locator as K007 |

## Critical

none

Notes (not critical):
- K073 and K079 use the arXiv pagination of lindgren2022spde, which differs from the journal article the .bib cites. The article has no page range, only article number 100599. Cite by section, or add the arXiv number.
- The library item cai1989small has no Page Offset, so a `--printed 1586` lookup fails. This does not affect the paper.
- K084 and K140: the claim "step sizes growing geometrically" is read through a_n = a q^{n-1} (q<1), so the regularization parameters shrink and the implicit step sizes 1/a_n grow. This is consistent, but Hanke-Groetsch never uses the word "step size".

Row counts per verdict: OK 27, MINOR 5 (K071, K073, K074, K079, K142), LOCATOR 0, UNSUPPORTED 0, HYPOTHESIS 0, UNREAD 0. Total 32.
