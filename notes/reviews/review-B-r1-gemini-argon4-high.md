Here are the twenty changes that would most improve the manuscript’s readability for a researcher in scale-space theory and mathematical imaging, ranked from highest to lowest impact.

---

### 1. Unify the notation for the smoothing range ($ct$ vs. $t$ vs. $s$ vs. $r$) and scale ($t$)
* **Page reference:** Pages 7–14, 18–35, 37–56, 61–76, 80–85 (especially the mid-page switch on p. 9, Section 3.3 on p. 35, the notation block on p. 37, Section 5.2 on pp. 66–69, and Section 6 on p. 75).
* **What is wrong:** The central physical length of a smoothing step—its *range*—changes symbol four times across the manuscript, often colliding with the scale variable $t$ or the radial frequency $r$:
  1. In Sections 2.2–2.3 (pp. 7–10), Section 3.3 (p. 35), and Theorem 5.3 (p. 69), $t$ is the *scale* of the pyramid level and the octave step’s range is $ct$ (with Definition 2.7 on p. 9 using $r$ for range).
  2. Halfway down p. 9 (*"Up to here $t$ is the scale of a family. From here on $t$ is also the range of a kernel"*), and throughout Sections 2.4–2.5, 3.1–3.2, 4.1, 4.3–4.5, 5.2 (Proposition 5.2), and 5.3, $t$ becomes the *range* of the step ($(1 - t^2\Delta)u = f$, $\rho = h/t$).
  3. In Sections 4.2, 4.6, 4.7, and 6 (pp. 40, 61–62, 75–84), the step’s range switches to $s$ ($(1 - s^2\Delta_h)u = f$, $\rho = h/s$).
  4. On pp. 69–70 (*"The paragraphs on roughness below write $r$ for a range"*), the range switches back to $r$, which elsewhere denotes either radial frequency $|\omega|$ (pp. 19–21, 26–27) or an alias class in $(\mathbb{Z}/q)^2$ (pp. 45–54).
* **Concrete fix:** Reserve $t$ exclusively for the pyramid’s scale parameter and choose a single symbol (e.g., $s$, or $\tau_0 / r_0$ if $s$ is needed as a secondary scale in $\mu_{s,t}$) for the spatial range of a single smoothing step throughout Sections 2.4–7, writing $\rho = h/s$ everywhere and $s = ct$ when connecting a single step to the octave $[t, qt]$ of the full pyramid.

---

### 2. Move the Lean 4 verification manifest (Section 1.1) to an appendix
* **Page reference:** Pages 4–6 (Section 1.1, *"What is machine-checked"*).
* **What is wrong:** Before the reader has seen a single mathematical definition, Section 1.1 spends two full pages listing Lean package version numbers (`ScaleSpaceCore v0.5.0`, `AffineHemigroup v0.1`), logical axioms (`propext, Classical.choice, Quot.sound`), clause-by-clause formalization exceptions for theorems that will not appear for another 40–60 pages (e.g., Proposition 3.19(3), Proposition 4.9(3)–(4), Proposition 5.4(4)–(5)), and nine lines of raw terminal output (p. 5). For a mathematical-imaging researcher, this halts the narrative momentum at page 4.
* **Concrete fix:** Replace Section 1.1 with a single three-sentence paragraph at the end of the Introduction stating that all numbered statements in Sections 3–5 (with the paper-proved exceptions in Proposition 4.9(3)–(4)) are machine-checked in Lean 4 on Mathlib, and move the full audit log, package dependencies, and terminal declarations from pp. 4–6 to an Appendix.

---

### 3. Replace the opaque probabilistic black box in Section 2.6 with a five-line Fourier/Taylor explanation of the Lévy measure of a resolvent mask
* **Page reference:** Pages 14–16 (Section 2.6, *"Grid pyramids and exactness"*) and pages 18–19 (Proposition 3.1).
* **What is wrong:** The intended reader is not assumed to know infinitely divisible laws or Lévy measures, nor to have the companion paper [12] open. Section 2.6 introduces compound Poisson laws and the Lévy–Khintchine theorem abstractly in one paragraph (p. 14), invokes an *unrestated* criterion from the companion paper (Proposition 6.9(1) of [12], p. 15), and states formulas for the Lévy measures $\nu_w = \sum_{k\ge 1}\frac{p^k}{k}\sigma^{*k}|_{\Gamma\setminus\{0\}}$ and $\nu_1$ (pp. 16, 18) without explaining *how* they arise or *why* their lattice support prevents isotropy.
* **Concrete fix:** Add a short paragraph in Section 2.6 (p. 15) showing the elementary Fourier connection: for any resolvent mask $\hat{w}(\omega) = (1-p)/(1-p\hat{\sigma}(\omega))$, the Taylor series of $\log(1-z)$ gives
  $$-\log \hat{w}(\omega) = \sum_{k\ge 1} \frac{p^k}{k}\bigl(1 - \hat{\sigma}(\omega)^k\bigr) = \int_{\mathbb{R}^d\setminus\{0\}} \bigl(1 - e^{i\langle\omega,x\rangle}\bigr)\,\nu_w(dx),$$
  so the spatial weights of $\sum_{k\ge 1}\frac{p^k}{k}\sigma^{*k}$ off the origin *are* the Lévy measure $\nu_w$. Then state explicitly that because the Lévy measure uniquely determines the law and is supported on the countable set $\Gamma_q = \bigcup_{m\in\mathbb{Z}} q^m\Gamma$ (or strictly on the coordinate axes for the separable frame mask in (2.2)), no knot kernel can be rotation-invariant in $\mathbb{R}^2$. Also restate Proposition 6.9(1) of [12] explicitly in Section 2.6 rather than relegating it to the unstated list in Section 2.7 (p. 17).

---

### 4. Bring the master stencil-comparison table (Table 5) forward to Section 3.1 (or Section 1)
* **Page reference:** Pages 2–4 (Section 1), pages 18–31 (Section 3.1), and page 57 (Table 5).
* **What is wrong:** The paper’s primary practical contribution for an implementer is the trade-off between the five-point Laplacian, Collatz’s nine-point Laplacian, and the full Mehrstellen scheme (positivity, maximum principle on $\mathcal{N}_4$ vs. $\mathcal{N}_8$, $O(\rho^2)$ vs. $O(\rho^4)$ accuracy and isotropy, and subsampling plateau). These properties are proved across pages 18–31, but Table 5—which synthesizes them side by side—is buried on page 57 inside Section 4.5 (*"The other corners"*).
* **Concrete fix:** Move Table 5 to the end of Section 3.1 (p. 31, where the three bullet points currently summarize it in prose, and where p. 31 already forward-references Table 5), or split it into a stencil-property table at the end of Section 3.1 and a decimation-error summary in Section 4.4, and reference that table directly in the Introduction (p. 2).

---

### 5. Replace bare numbers ("sense (1)", "sense (2)", "sense (3)") for the three notions of exactness with descriptive names
* **Page reference:** Pages 11 (Definition 2.10), 14 (Definition 2.18), 15 (Definition 2.20), 17, 31, 34, 43, 44, 61, 86, and 87.
* **What is wrong:** The paper defines an *"exact cascade on one grid"* (Definition 2.10, p. 11) and *"three senses of exact"* (Definition 2.20, p. 15). Later sections repeatedly write sentences like *"The failure in sense (2) leaves sense (3) untouched"* (p. 34), *"Its subsample is exact in sense (2) only at $\gamma = 1$... so the computation is exact in sense (1)"* (pp. 43–44), and *"Sense (2) is settled for two families only. The obstruction of Proposition 2.21 is about the ladder, sense (3) of exactness"* (p. 86). The reader is forced to flip back to page 15 every time to decode the numbers.
* **Concrete fix:** Give the three senses self-explanatory labels in Definition 2.20 and use those labels throughout the text:
  - Sense (1) $\to$ **exact evaluation** (or *arithmetic exactness*);
  - Sense (2) $\to$ **exact subsampling** (or *subsampling closure* within a grid family);
  - Sense (3) $\to$ **exact grid pyramid** (or *hemigroup exactness*).

---

### 6. Disentangle physical lattice coordinates ($hn \in h\mathbb{Z}^d$) from integer grid indices ($n \in \mathbb{Z}^d$)
* **Page reference:** Pages 7 (Section 2.1), 8 (Definition 2.5), 12 (Proposition 2.11(2)), 15 (Definition 2.20(2)), 16 (Proposition 2.21(3)), 19 (proof of Proposition 3.1), 23 (Definition 3.7), 25 (Proposition 3.12), and 31 (Proposition 3.19).
* **What is wrong:** Kernels on $h\mathbb{Z}^d$ are sometimes written as functions of physical position $x = hn \in h\mathbb{Z}^d$ and sometimes as functions of integer indices $n \in \mathbb{Z}^d$:
  - On p. 16 (Proposition 2.21(3)), the sampled Laplace mask is written $\lambda_a^{\mathrm{L}}(hn) := \frac{1-a}{1+a}a^{|n|}$, whereas on p. 25 (Proposition 3.12) the same symbol is written $\lambda_a^{\mathrm{L}}(n) := \frac{1-a}{1+a}a^{|n|}$.
  - On p. 15 (Definition 2.20(2)), subsampling on $h\mathbb{Z}^d$ is written $m \mapsto \lambda(qhm)$, whereas on p. 31 (Proposition 3.19) and p. 44 (Definition 4.5) it is written $m \mapsto \Lambda_t^{(h,\gamma)}(qm)$ or $k \mapsto K(qk)$.
  - On p. 8 (Definition 2.5), a neighbourhood is $\mathcal{N} \subset h\mathbb{Z}^d\setminus\{0\}$, whereas on p. 23 (Definition 3.7) it is $\mathcal{N} \subset \mathbb{Z}^d\setminus\{0\}$ with the apology *"kernels on $h\mathbb{Z}^d$ being indexed by $\mathbb{Z}^d$"*.
  - On p. 19 (proof of Proposition 3.1), the proof has to translate mid-paragraph: *"Read $\kappa_t^9$ and $\sigma_9$ as laws on $h\mathbb{Z}^2 \subset \mathbb{R}^2$, with the mass of $n$ placed at $hn$... In the coordinates of the statement, with the mass of $hn$ read at $n$, this is $\mathbb{Z}^2\setminus\{0\}$."*
* **Concrete fix:** Fix one convention in Section 2.1: index all discrete arrays by integer multi-indices $n \in \mathbb{Z}^d$ (with transform $\widehat{K}(\theta) = \sum_{n\in\mathbb{Z}^d} K(n)e^{i\langle n,\theta\rangle}$ at phase $\theta = h\omega$), and when embedding a discrete array into $\mathbb{R}^d$ as a Borel measure on $h\mathbb{Z}^d$, denote the embedded measure distinctly (e.g., $\mu_K^{(h)} := \sum_{n\in\mathbb{Z}^d} K(n)\delta_{hn}$, so that $\widehat{\mu_K^{(h)}}(\omega) = \widehat{K}(h\omega)$).

---

### 7. Trim the unused clauses (2)–(5) of Theorem 2.8 and their four preliminary definitions from Section 2.3
* **Page reference:** Pages 9–10 (bulleted definitions on p. 9 and Theorem 2.8, clauses (2)–(5) on p. 10).
* **What is wrong:** On page 9, the text states: *"This paper uses clause (1) of the next theorem, and the definition above is all that clause needs. The other clauses are restated so that the theorem can be read whole. They use four terms of the theory paper."* It then defines self-decomposable laws, admissible exponents $\mathcal{A}_d$, polar profiles $k_d$, Pólya frequency densities, total positivity, and the dilogarithm $\mathrm{Li}_2(z)$, followed by four dense clauses in Theorem 2.8 on zero-crossings of projected records, unbounded $L^1$ generators on $W^{2,1}(\mathbb{R}^d)$, and weak limits as $q \downarrow 1$. None of this apparatus is ever used in the paper.
* **Concrete fix:** Restate only Clause (1) of Theorem 2.8, delete the four preliminary bullet definitions on pp. 9–10, and replace Clauses (2)–(5) with a brief two-sentence remark noting that [12, Theorem 5.4] also establishes uniqueness, projection monotonicity, the scale generator, and the $q \downarrow 1$ continuum limit.

---

### 8. Promote the intuitive asymptotic reading of the 2D subsampling discrepancy in Section 4.4, and move the long technical proofs of Propositions 4.9 and 4.11 to an appendix
* **Page reference:** Pages 46–54 (Lemma 4.8, Proposition 4.9, and Proposition 4.11).
* **What is wrong:** Section 4.4 contains one of the paper’s most illuminating insights for an imaging reader—the expansion on pp. 47–48 showing *why* 1D subsampling at index 1 is exact ($Y_0 = \frac{q^2-1}{12}$ cancels the $O(\rho^2)$ frequency-Symbol defect) whereas in 2D the $q^2-1$ alias points produce $Y_0 > \frac{q^2-1}{12}$, leaving an irreducible $O(\rho^2)$ discrepancy $\xi_q u$ equivalent to shifting mass $\xi_q \rho^2$ to the origin. Currently, this key explanation is buried as an unheaded remark after Proposition 4.9, followed by seven uninterrupted pages (pp. 48–54) of technical Littlewood–Paley dyadic partition estimates and difference bounds.
* **Concrete fix:** Give the asymptotic expansion on pp. 47–48 and the error-contraction summary on p. 54 prominent bold subheadings (*"Why 2D subsampling fails to be exact at order $\rho^2$"* and *"Why the subsampling errors do not accumulate across levels"*), and move Lemma 4.8 together with the detailed multi-page proofs of Propositions 4.9 and 4.11 (pp. 48–54) to an appendix, keeping a concise proof sketch in the main text.

---

### 9. Complete the discrete Hessian story in Section 5.3 instead of deferring the mixed-derivative multiplier to the end of Section 6.4
* **Page reference:** Pages 71–74 (Section 5.3, Proposition 5.4) and pages 83–84 (end of Section 6.4).
* **What is wrong:** Section 5.3 sets out to find the grid counterpart of the continuum Hessian identity $\partial_i\partial_j u = t^{-2} R_i R_j (f - u)$. Proposition 5.4(1)–(2) gives the trace $\Delta_h u$ and diagonal entries $\delta_i^2 u$ from $u - f$, and Clauses (3)–(5) construct the non-local half-sample difference $S_i$ satisfying $S_i^2 = \delta_i^2$. However, Section 5.3 stops without ever stating how $S_1 S_2$ acts on a five-point step or on the level difference $f - u$! The reader does not see the resulting discrete Hessian multiplier $-\frac{v_i v_j}{1 + s^2|v|^2}$ (with $v_i = 2\sin(\vartheta_i/2)$) until the very last paragraph of Section 6.4 on page 84.
* **Concrete fix:** Add a remark or clause directly in Proposition 5.4 (p. 72/74) stating that with $S_i$ from Clause (4), the discrete Hessian operator with entries $H_{ij} = S_i S_j$ ($H_{ii} = \delta_i^2$) satisfies
  $$S_i S_j u = t^{-2} P_{ij}(u - f)$$
  where $P_{ij}$ has the bounded multiplier $\frac{v_i v_j}{|v|^2} = \frac{4\sin(\vartheta_i/2)\sin(\vartheta_j/2)}{D_h(\vartheta)}$ (the exact grid analogue of $-R_i R_j$), and its composition with the five-point step has multiplier $-\frac{v_i v_j}{1 + t^2|v|^2}$.

---

### 10. Add a clear overview contrasting the four different reference comparators used across Sections 4 and 6
* **Page reference:** Pages 35 (Section 3.3), 44 and 52 (Definition 4.10), 62 (Section 4.7, Table 7), 76 (Section 6.1, Table 8), and 80 (Section 6.3, Table 10).
* **What is wrong:** Across the numerical sections, the decimated grid pyramids are evaluated against four distinct reference objects:
  1. **The sampled continuum $n$-step kernel $\mathcal{S}_n$** (Table 3, p. 55; Figure 4, p. 56): $n$ continuum octave steps applied to $\delta_0$, sampled on $q^n h\mathbb{Z}^2$ and renormalized.
  2. **The undecimated finest-grid discrete cascade** (Table 7, p. 62): the discrete stencil’s own cascade $\kappa_s * \kappa_{2s} * \dots$ computed on the finest grid without intermediate decimation, then sampled at level $k$.
  3. **The band-limited Matérn pyramid** (Table 8, p. 76; Figure 7, p. 77): applying $(1+s^2|\omega|^2)^{-1}$ in the DFT domain and *decimating after every step*.
  4. **The once-sampled continuum level** (Table 10, p. 81; Figure 9, p. 80): applying the $n$-step continuum transfer $\mathcal{C}_n$ in the DFT domain on the finest grid and *sampling once* at level $n$ without renormalizing.
  Because these comparators are introduced piecemeal, it is easy for a reader to confuse what Table 7, Table 8, and Table 10 are isolating (e.g., why Table 7 has zero error at level 1 while Table 8 and Table 10 do not).
* **Concrete fix:** Add a short summary table or bulleted overview at the beginning of Section 6 (p. 75–76) explicitly listing the comparators, what error source each isolates (stencil discretization error vs. inter-level decimation/aliasing error), and which table/section uses each.

---

### 11. Standardize the error units across Table 3, Figure 4, Table 5, Table 8, Figure 9, and Table 10
* **Page reference:** Pages 55 (Table 3), 56 (Figure 4), 57 (Table 5), 76 (Table 8), 80 (Figure 9), and 81 (Table 10).
* **What is wrong:** Errors are reported in shifting units across tables and figures, creating confusion:
  - Table 3 (p. 55) reports $\mathrm{TV}(A_n, \mathcal{S}_n)$ in **percent** ($0.0228\%$ at $\rho=0.1$), whereas Figure 4 (p. 56) plots $\mathrm{TV}(A_n, \mathcal{S}_n)/\rho^2$ as a **raw fraction** divided by $\rho^2$ ($0.0228$ on the axis), and Table 5 (p. 57) writes $0.0228\rho^2$ with a footnote warning that *"TV is a fraction, not a percent: the plateau $0.0228\rho^2$ at $\rho=0.1$ is the $0.0228\%$ of Table 3"* (an accidental numerical coincidence because $\rho^2 = 0.01 = 1\%$ at $\rho=0.1$).
  - Similarly, Table 8 (p. 76) and the panel titles of Figure 9 (p. 80) report image RMS differences in **percent** of input contrast ($0.27\%$ at level 2, $\rho=0.5$), whereas Table 10 (p. 81, corresponding to the right panel of Figure 9) reports the same distance **divided by $\rho^2$, in units of $10^{-3}$** of contrast ($10.9$ at level 2, $\rho=0.5$).
* **Concrete fix:** Use consistent units across paired tables and figures: either report all errors in percent of mass / percent of contrast (and write $2.28\,\rho^2\,\%$ in Table 5 and $\text{distance (\%)} / \rho^2$ in Figure 4, Figure 9, and Table 10), or list both the raw percentage and the $\rho^{-2}$-scaled value side by side.

---

### 12. Prune Lean-formalization scaffolding and repetitive audit tags from the printed proofs
* **Page reference:** Pages 19 (Proposition 3.1), 22, 25, 27–28 (Proposition 3.14(3)), 29, 30, 31, 34, 39, 43 (Proposition 4.4(1)), 45, 46, 47, 59, 60, 64, 66–68 (Proposition 5.2), and 72–73 (Proposition 5.4).
* **What is wrong:** Because the printed proofs follow the Lean 4 formalization step by step, they frequently include lengthy textbook verifications of elementary facts that obscure the actual mathematical argument:
  - In Proposition 3.1 (p. 19), three paragraphs are spent proving from countable additivity of disjoint events that the sum of $k$ i.i.d. discrete random variables has law $\sigma_9^{*k}$ and stopping at an independent geometric time gives $\sum_{k\ge 0}(1-p)p^k\sigma_9^{*k}$.
  - In Proposition 3.14(3) (pp. 27–28), a full page is spent deriving walk-counting formulas and printing 27-digit rational numbers over $2^{91}$ and $2^{89}$ to enclose $\chi_{(1,1)}$ and $\chi_{(2,0)}$ to $10^{-7}$, when Proposition 3.18 (p. 30) only needs the sign $\chi_{(1,1)} > 0$ (which the last two lines of p. 28 note already follows at $K=6$) and never uses $\chi_{(2,0)}$ at all.
  - In Proposition 4.4(1) (p. 43), Proposition 5.2 (pp. 66–67), and Proposition 5.4 (p. 72, items (F1)–(F5)), pages are spent re-proving associativity of $L^1$ convolution, basic Schwartz/Plancherel duality, and Parseval’s theorem on the torus.
  - Fourteen proofs end with the standalone boilerplate sentence *"The proof uses no cited fact."*
* **Concrete fix:** Replace routine measure-theoretic and Fourier-series preliminaries (such as (F1)–(F5) on p. 72 and the event decompositions on p. 19) with one-line invocations of standard harmonic analysis, shorten the proof of Proposition 3.14(3) to the $K=6$ positivity bound (moving the 30-term rational enclosure to a footnote or the repository note), and delete the fourteen repeated *"The proof uses no cited fact"* lines (which are already covered in Section 1.1).

---

### 13. Rename and relocate Section 4.5 (*"The other corners"*) so it does not interrupt the Matérn computation narrative
* **Page reference:** Pages 3 (Introduction), 56–61 (Section 4.5, *"The other corners"*).
* **What is wrong:** First, the jargon *"corners"* and *"Cin family"* (first used without definition on p. 3 of the Introduction) comes from the author’s companion preprint [11] and is opaque to an outside reader until p. 56–57 explains that "Cin" is the entire cosine integral $\mathrm{Cin}(z) = \int_0^z (1-\cos v)\,dv/v$ and that "corners" refers to extreme/named rays of an admissible cone in [11]. Second, Section 4.5 spends five pages developing Bessel-function ring-quadrature bounds (Proposition 4.12, Theorem 4.13) and Niven’s theorem (Lemma 4.14) for pure-jump Cin cascades right in the middle of Section 4, separating the Matérn subsampling analysis (Section 4.4) from the Matérn cost and image benchmarks (Sections 4.6–4.7).
* **Concrete fix:** Define "Cin (cosine-integral)" on its first mention on page 3; rename Section 4.5 to *"Other scale-space families in the plane: Gaussian, stable, Student-t, and cosine-integral (Cin) cascades"*; and move it to the end of Section 4 (after Section 4.7, as Section 4.7) so that the theoretical and experimental analysis of the Matérn pyramid flows continuously from Section 4.4 to the timings and numerical run.

---

### 14. Unify the dimensionless phase symbols ($\Phi_5, \Phi_9, \Phi^*$ vs. $\tilde{D}, \tilde{D}_5, \tilde{D}_9$) and define $\Phi_5$ before using it
* **Page reference:** Pages 13 (Definition 2.15), 26–27 (Proposition 3.14), 30 (Proposition 3.18), and 44–46 (Definition 4.5 and Lemma 4.7).
* **What is wrong:** In Section 2.5 (p. 13), the dimensionless symbol of the nine-point Laplacian as a function of phase $\theta = h\omega$ is defined as $\Phi_9(\theta) := h^2 D_9(\theta/h)$, and Section 3.1 (p. 27) defines $\Phi^*(\theta) := h^2 D^*(\theta/h)$. In the proof of Proposition 3.14(3) on p. 27 (line 36), $\Phi_5$ is used without ever having been defined. Then, in Section 4.4 (Definition 4.5, p. 44, and Lemma 4.7, p. 46), the notation $\Phi_9$ is abandoned and replaced by $\tilde{D}(\theta) := h^2 D(\theta/h)$, $\tilde{D}_5(\theta)$, and $\tilde{D}_9(\theta)$ for the exact same functions.
* **Concrete fix:** Define $\Phi_5(\theta) := h^2 D_5(\theta/h) = g(\theta_1) + g(\theta_2)$ alongside $\Phi_9(\theta)$ in Definition 2.15 (p. 13), and use $\Phi_5, \Phi_9$ (with $\Phi \in \{\Phi_5, \Phi_9\}$) consistently in Section 4.4 instead of introducing $\tilde{D}_5, \tilde{D}_9$.

---

### 15. Reconcile the mismatched parameters between Table 1, Table 2, Figure 3, and the prose in Section 3.3, and explain the 1D range parameterization choice ($ct$ vs. $t_h$)
* **Page reference:** Pages 35–38 (Section 3.3, Table 1, Table 2, and Figure 3) and page 55 (Table 3).
* **What is wrong:**
  1. In Table 2 (p. 37), accumulated aliasing is tabulated after **five** levels ($\alpha_5$), whereas in Figure 3 (right panel, p. 38) the dotted curve plots accumulated aliasing after **four** levels ($\alpha_4$).
  2. In Table 1 (p. 37), the frame pyramid’s anisotropy is tabulated only at $\rho = 0.05$, while the prose on p. 35 compares the five-point pyramid against the frame pyramid at $\rho = 1$ using four numbers ($0.0101, 0.0300, 0.0505, 0.0669$, vs. $0.0016, 0.0049, 0.0086, 0.0134$) that are omitted from Table 1.
  3. On p. 35, the frame pyramid is matched to the five-point pyramid by setting the sampled Laplace parameter to $a = e^{-\rho}$, which corresponds to a 1D three-point resolvent range $t_h = ct(1 - \rho^2/24 + \dots) < ct$. Because $t_h < ct$, the two pyramids have slightly different effective smoothing ranges at larger $\rho$ (which is why Table 3 on p. 55 has to separate *"line, three-point"* from *"line, sampled"*), but Section 3.3 does not explain whether this range shift accounts for part of the aliasing crossover in Table 2.
* **Concrete fix:** Plot and tabulate the same level count (either $\alpha_4$ in both or $\alpha_5$ in both) in Table 2 and Figure 3; add the $\rho = 1$ column (or row) to Table 1 so the numbers discussed on p. 35 are visible in the table; and add two sentences on p. 35 explaining why the frame pyramid is matched by $a = e^{-\rho}$ rather than by $t_h = ct$ (and how little that $O(\rho^2)$ shift affects Table 2 for $\rho \le 1$).

---

### 16. Harmonize the units and array sizes in the computational cost table (Table 6)
* **Page reference:** Page 61 (Section 4.6, Table 6).
* **What is wrong:** In Table 6, the column header reads `multiply–adds (count)`, but the caption notes that the transform row (`81.5`) is counted in **flops** (about two flops per multiply–add), while all other rows (`3.8`, `18.8`, `9.0`, `175.3`) are in **multiply–adds**. Putting mixed units in a single column visually inflates the transform’s operation count by a factor of 2 relative to every other row. In addition, the operation counts for the transform and sparse LU are computed at $n_{\mathrm{px}} = 256$, whereas the timing columns in the same table are at $n_{\mathrm{px}} = 512$ and $n_{\mathrm{px}} = 1024$.
* **Concrete fix:** Report all rows in the third column of Table 6 in the same unit (e.g., multiply–adds, with the transform row listed as `~41 (81.5 flops)`), and evaluate the $n_{\mathrm{px}}$-dependent operation counts at $n_{\mathrm{px}} = 512$ to match the primary timing column.

---

### 17. Translate companion-paper terminology ("Stratum 1, 2, 3", "canonical discrete gauge", "knots", "rungs", "ladder") into standard scale-space language and prune unused terms
* **Page reference:** Pages 7–11 (Section 2.2, Lemma 2.2, Definitions 2.3 and 2.4, Theorem 2.9) and page 84 (Section 7).
* **What is wrong:** Section 2.2 imports several bespoke terms from [12]: *"Stratum 1, 2, 3"* (Definition 2.3), *"canonical discrete gauge"* (Lemma 2.2(3)), *"knots"*, *"rungs"*, and *"ladder"* (Definition 2.4). Moreover, as noted on p. 11, the word *"family"* is used in two incompatible ways: a two-parameter scale-space hemigroup $(\mu_{s,t})_{0\le s\le t}$ (Definition 2.1) versus a one-parameter set of kernels $(\kappa_t)_{t>0}$ indexed by range. "Stratum 1/2/3" is barely used outside Section 2.3, and "canonical discrete gauge" is simply a reparametrization of the scale axis so that one pyramid step corresponds to $t \mapsto qt$.
* **Concrete fix:** Add a one-sentence gloss after Lemma 2.2(3) and Definition 2.4 translating *"canonical discrete gauge"* (*"i.e., reparametrizing scale so that subsampling by $q$ corresponds to multiplying scale by $q$"*) and *"knots / ladder"* (*"the discrete pyramid scales $q^n$ and the sequence of octave transition kernels between them"*); replace *"inside stratum 2"* in prose with *"$q$-covariant families"*; and distinguish a two-parameter *scale-space hemigroup* $(\mu_{s,t})$ from a one-parameter *kernel family* $(\kappa_t)$ indexed by range.

---

### 18. Make Section 4.3 self-contained by removing inline citations to [7] from the formal statement of Proposition 4.4
* **Page reference:** Pages 41–43 (Section 4.3, especially Proposition 4.4) and page 64 (Lemma 5.1).
* **What is wrong:** Unlike Sections 3, 4.1, 4.4, and 5—whose theorem statements are self-contained—the formal statement of Proposition 4.4 cites `[7, Prop. F.1, p. 93]`, `[7, Prop. F.1(2)]`, and `[7, Prop. 4.4, p. 38]` six times inside the proposition text itself (e.g., *"These increments satisfy the cascade hypothesis of [7, Prop. F.1]"*, *"the hypotheses of [7, Prop. 4.4, p. 38]"*). It also uses $\mathrm{PD}(d)$ (the cone of $d\times d$ symmetric positive-definite matrices) without defining it in Section 2.1, and redefines $D_A f := |\det A|^{-1}f(A^{-1}\cdot)$ on functions (p. 42 and again in Lemma 5.1 on p. 64) after Section 2.1 (p. 7) defined $D_A \mu := A_*\mu$ on measures.
* **Concrete fix:** Define $\mathrm{PD}(d)$ and the density dilation $D_A f$ once in Section 2.1 (p. 7); state the cascade property $\nu_{s,s''}^{(i)} = \nu_{s',s''}^{(i)} * \nu_{s,s'}^{(i)}$ directly inside Proposition 4.4(1); and move the attribution to `[7, Prop. F.1 and Prop. 4.4]` into the prose paragraph preceding Proposition 4.4.

---

### 19. Restructure the opening of Section 7 ("Discussion") into a direct, actionable implementation guide
* **Page reference:** Pages 84–86 (Section 7, *"Discussion"*).
* **What is wrong:** The Introduction (pp. 2, 4) promises that *"This paper is written for the implementer"* and that *"Section 7 reads the results as advice for computing a pyramid."* However, pages 84–85 of Section 7 read like a second abstract, summarizing every proposition in numerical order with dense parenthetical citations rather than giving the implementer a concise recipe.
* **Concrete fix:** Open Section 7 (p. 84) with a concise, structured *"Summary for the implementer"* (3–4 short bullet points or a decision box) stating:
  1. **How to compute a level on periodic grids:** 2D FFT division $\widehat{u} = (1 + s^2 D(\omega))^{-1}\widehat{f}$ at fixed grid-to-range ratio $\rho = h/s$ (typically $\rho \in [0.25, 0.5]$), followed by $q$-fold decimation.
  2. **Which stencil to choose:** Five-point $D_5$ (default; preserves the axis-neighbour maximum principle and unconditional positivity), Collatz nine-point $D_9$ (when $O(\rho^4)$ passband isotropy is required, trading $\mathcal{N}_4$ for $\mathcal{N}_8$), full Mehrstellen $D^*$ (when $O(\rho^4)$ closeness to the continuum levels matters more than the maximum principle, valid for $\rho \le 2\sqrt{2}$), or recursive 1D passes (only when $O(1)$ speed on non-periodic grids outweighs a fixed $\sim 1.3\%$ passband anisotropy).
  3. **How to read the second-order jet at level $k$:** Store the pre-decimation difference $b = f - u$; read the discrete Laplacian directly as $\Delta_h u = -s^{-2}b$ and the full Hessian via the half-sample multiplier $-\frac{v_i v_j}{|v|^2} s^{-2}\widehat{b}$.

---

### 20. Rewrite the Abstract so it is accessible without prior knowledge of the companion paper and fix minor notation collisions in Section 5
* **Page reference:** Page 1 (Abstract) and pages 66–74 (Section 5.2–5.3).
* **What is wrong:**
  1. The Abstract (p. 1) is a single 290-word paragraph packed with undefined terms from the companion paper (*"under one dilation ratio $q$ and up to a relabelling of the scale"*, *"whose mask is carried by a lattice and whose steps are the octave steps of one family covariant under $q$"*, *"one resolvent of either of the first two stencils per step"*) and ends with Lean 4 implementation details.
  2. In Section 5 (pp. 65–74), the imaginary unit silently changes from $i$ (used throughout Sections 2–4) to $\sqrt{-1}$ because $i, j$ are used as coordinate indices, and in the proof of Proposition 5.2(4) (p. 68, line 14) the symbol $\rho(\omega)$ is used for a Fourier multiplier, colliding with the paper’s primary parameter $\rho = h/t$.
* **Concrete fix:** Trim the Abstract to ~180 words focused on the four core takeaways for an imaging reader (why the implicit Helmholtz step $(1 - c^2t^2\Delta)^{-1}$ is computed via a 2D grid Laplacian solve rather than 1D directional passes; the exact trade-offs between the five-point, Collatz nine-point, and full Mehrstellen stencils in positivity, maximum principle, and isotropy; the uniform $O(\rho^2)$ transfer bound across decimated levels; and the second-order Riesz/level-difference Hessian identity). In Section 5, rename the temporary multiplier $\rho(\omega)$ on p. 68 to $m_{ij}(\omega)$ and add a brief sentence at the start of Section 5.2 noting that $\sqrt{-1}$ denotes the imaginary unit whenever $i,j$ index spatial coordinates.
