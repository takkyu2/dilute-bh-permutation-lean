# Poisson–Dirichlet Exchange Cycles in the Dilute Three-Dimensional Bose–Hubbard Gas

Consider $N$ soft-core bosons on the three-dimensional periodic cubic torus
$\Lambda = (\mathbb{Z} / \ell\mathbb{Z})^3$ of integer side length
$\ell = L + 3 \ge 3$ ($L \in \mathbb{N}$), with unit nearest-neighbor hopping
and on-site repulsion $g \ge 0$ (density $\rho = N / \ell^3$). Acting on
ordered particle configurations $X \in \Lambda^N$ (allowing coincident sites),
the canonical Hamiltonian and named permutation weights at inverse temperature
$\beta > 0$ are

$$
H = \sum_{i=1}^N (-\Delta_i) + g \sum_{i < j} \mathbf{1}_{X_i = X_j},
\qquad
M_g(\pi) = \sum_{X \in \Lambda^N} \bigl[\exp(-\beta H)\bigr]_{X,\thinspace X \circ \pi},
\qquad
p_g(\pi) = \frac{M_g(\pi)}{\sum_{\sigma \in S_N} M_g(\sigma)},
$$

where $-\Delta$ has diagonal entry $6$ and nearest-neighbor entry $-1$. The
additive shift $6N$, like any chemical-potential term $-\mu N$ at fixed $N$,
cancels from the normalized law $p_g \in \mathcal{P}(S_N)$, while
`canonical_trace` identifies the denominator $\sum_\sigma M_g(\sigma)$ with
$N!$ times the canonical bosonic partition function on the full symmetric
$N$-particle sector (spanned by the orthonormal orbit-sum columns of
`symBasis` over all multisets of $N$ sites with repetitions). At absolute
temperature $T > 0$ we set $\beta = 1/T$; at $T = 0$, `lawAt` takes the
fixed-volume limit $\lim_{\beta \to \infty} p_g$, which `zero_temperature`
proves exists and equals the uniform law $U_N(\pi) = 1/N!$ on $S_N$ for every
$L, N \in \mathbb{N}$ and $g \ge 0$. Total variation distance is
$d_{\mathrm{TV}}(p, q) = \tfrac{1}{2} \sum_{\pi \in S_N} \lvert p(\pi) - q(\pi) \rvert$.

Building on thirteen foundational Bose–Hubbard modules adapted from
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25576090)), this standalone Lean
4.36.0 / Mathlib v4.36.0 formalization proves twenty-two theorems characterizing
the full named permutation law and its cycle statistics across two dilute
regimes:

**1. Total variation convergence to the ideal gas and joint Poisson / $\mathrm{PD}(1)$ limit at diffusion time.**
Let $\ell, N \to \infty$ with bounded $g \ge 0$ and $A = gN / \ell \le A_+$,
density $\rho = N / \ell^3 \le 2$, and inverse diffusion ratio
$\beta / \ell^2 \ge b_0 > 0$ eventually (allowing $g$ to vary and $\beta / \ell^2$
to oscillate without converging). Then the full $N$-particle interacting law
converges in total variation to the ideal Bose gas at the exact same
$\ell, N, \beta$ (`B13`):

$$
d_{\mathrm{TV}}(p_g, p_0) = \frac{1}{2} \sum_{\pi \in S_N} \lvert p_g(\pi) - p_0(\pi) \rvert \longrightarrow 0.
$$

Without assuming convergence of $\beta / \ell^2$, the same-cycle probability
$P_2(i, j) = \Pr[\pi \text{ joins } i \text{ and } j]$ converges uniformly to
$1/2$ across all distinct pairs $i \ne j$, and the decreasing vector of
normalized cycle lengths $p^\downarrow$ converges weakly in the $\ell^1$ norm
topology to Poisson–Dirichlet $\mathrm{PD}(1)$ (`diffusion_cycles`, with the
GEM(1) stick-breaking construction, pointwise $\ell^1$ convergence, and almost
sure unit total mass proved in `stick_partition`). Whenever
$\beta / \ell^2 \to b \in (0, \infty]$, for every fixed $k \in \mathbb{N}$ the
joint observation $(C_1, \dots, C_k, p^\downarrow)$ of the first $k$ cycle
counts and ranked cycle fractions converges weakly on $\mathbb{N}^k \times \ell^1$
(discrete $\mathbb{N}^k$ and normed $\ell^1$) to the independent product
$Q_{b, k} \otimes \mathrm{PD}(1)$ (`short_long`), where

$$
Q_{b, k} = \bigotimes_{j=1}^k \mathrm{Poisson}(\nu_j(b)),
\qquad
\nu_j(b) = \frac{1}{j} \sum_{z \in \mathbb{Z}^3} e^{-4\pi^2 b j \lvert z \rvert^2},
\qquad
\nu_j(\infty) = \frac{1}{j}.
$$

Moreover, $d_{\mathrm{TV}}(p_g, U_N)$ converges to the exact limiting gap
$D_b = \sup_k d_{\mathrm{TV}}(Q_{b, k}, Q_{\infty, k})$ (`distance_from_uniform`,
where Lean's `productGap b` equals $2 D_b$), which satisfies $D_\infty = 0$ and
(`finite_gap`)

$$
0 < D_b \le 1 - \exp\!\left(-\sum_{j=1}^{\infty} \Bigl(\nu_j(b) - \frac{1}{j}\Bigr)\right) < 1
\qquad (0 < b < \infty),
$$

including summability of the excess mean series. Thus short cycles retain a
detectable non-uniform bias at every finite diffusion ratio $b \in (0, \infty)$
even while the macroscopic cycle fractions follow $\mathrm{PD}(1)$. All three
limits extend to absolute-temperature sequences $T \ge 0$ with $T \ell^2$
bounded, allowing arbitrarily many exact $T = 0$ entries (`thermal_diffusion`).
In addition, `two_names` proves the explicit finite-box pair lower bound

$$
P_2(i, j) \ge \frac{1}{2} \exp\!\bigl(-0.02 - 3(2.1 g + 1.5 A(1 + A))\bigr)
\qquad (\ell \ge 16,\thinspace \beta \ge \ell^2,\thinspace g \ge 0,\thinspace i \ne j)
$$

with no density cap or large $N$ assumption.

**2. Fixed-tag uniformization and $\mathrm{PD}(1)$ below diffusion time.**
Consider the broader mesoscopic dilute window $0 < g \le G$, $0 < \rho \le 2$,
$0 \le T \le \Theta g \rho$ (common finite constants $G, \Theta$), healing
length $h = (g\rho)^{-1/2} \to \infty$, and $\log \ell = o(B)$, where
$B = \rho h^3 = h / g$ is the healing-volume particle scale. Neither a lower
bound on $\beta / \ell^2$, nor an upper bound on $g N / \ell$, nor any
divisibility of $\ell$ is required. For any injection
$e : \lbrace 0, \dots, k-1 \rbrace \hookrightarrow \lbrace 0, \dots, N-1 \rbrace$,
following each cycle until its first positive return to the range of $e$
uniquely determines an induced permutation $\Pi|_e \in S_k$ (`deleting_names`).
Then `K10` proves uniform convergence in total variation of $\mathcal{L}(\Pi|_e)$
to $U_k$ across all embeddings $e$ of any fixed size $k$, `K12` establishes
uniform finite-box thresholds $H, c > 0$ depending only on $(G, \Theta, k, \varepsilon)$
(with $P_2 \ge 1/4$ in `K12_pair`), `K11_pair` gives uniform convergence
$P_2 \to 1/2$ across all distinct pairs, and `K11_ranked` yields
$p^\downarrow \Rightarrow \mathrm{PD}(1)$ in $\ell^1$ whenever $N \to \infty$.
The explicit power-law sequence $g = 1$, $N = \ell^2$, $T = 1/\ell$
(`power_example`) satisfies this window with $\beta / \ell^2 = 1/\ell \to 0$
and lies strictly outside every auxiliary `Growing` regime (`induced_uniform`,
`below_diffusion`).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[comparator.json](comparator.json) specifies twenty-two comparison targets in
the `Dilute` namespace checked by Lake Comparator. [Challenge.lean](Challenge.lean)
(290 physical lines, 13,918 bytes) imports only `Mathlib` (within Palomar's
preferred 300-line / 32 KiB review surface) and leaves exactly twenty-two
`by sorry` statement slots. [Solution.lean](Solution.lean) proves all twenty-two
targets from [`BH/`](BH/) and [`Gas/`](Gas/) without importing `Challenge.lean`,
contains zero `sorry` placeholders, and depends solely on Lean's three standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`named_probability`](Challenge.lean#L181) | Proves `0 < totalMass`, nonnegativity, normalization $\sum_\pi p_g(\pi) = 1$, and conjugacy invariance $p_g(\sigma \pi \sigma^{-1}) = p_g(\pi)$ for all $L, N \in \mathbb{N}$, $g \ge 0$, $\beta > 0$. | [Solution](Solution.lean#L18) |
| [`two_names`](Challenge.lean#L185) | Explicit finite-box same-cycle lower bound $P_2(i, j) \ge \tfrac{1}{2} \exp(-0.02 - 3(2.1 g + 1.5 A(1+A)))$ for $\ell \ge 16$, $g \ge 0$, $\beta \ge \ell^2$, $i \ne j$. | [Solution](Solution.lean#L24) |
| [`diffusion_examples`](Challenge.lean#L189) | Non-vacuity witness showing $L_n = n$, $N_n = n + 3$, $g_n = g \ge 0$, $\beta_n = b (n+3)^2$ satisfies `Diffusive` and `AsRatio (some b)` for every $b > 0$. | [Solution](Solution.lean#L29) |
| [`B13`](Challenge.lean#L194) | Full $N$-particle total variation convergence $d_{\mathrm{TV}}(p_g, p_0) \to 0$ at matching $(\ell, N, \beta)$ under `Diffusive` (no convergence of $\beta / \ell^2$ required). | [Solution](Solution.lean#L35) |
| [`stick_partition`](Challenge.lean#L198) | Proves `sortMass M i = ranked M i` for every finite multiset, pointwise $\ell^1$ convergence $\mathrm{gem}_k(u) \to \mathrm{pd}(u)$ for all $u$, nonnegativity/antitonicity everywhere, and $\lVert \mathrm{pd}(u) \rVert_1 = 1$ a.s. | [Solution](Solution.lean#L41) |
| [`short_long`](Challenge.lean#L205) | Joint weak convergence of $(C_1, \dots, C_k, p^\downarrow)$ on $\mathbb{N}^k \times \ell^1$ to $Q_{b,k} \otimes \mathrm{PD}(1)$ under `Diffusive` and `AsRatio r b` ($b \in (0, \infty]$), plus nonnegativity and normalization of $Q_{b,k}$. | [Solution](Solution.lean#L49) |
| [`distance_from_uniform`](Challenge.lean#L211) | Proves $d_{\mathrm{TV}}(p_g, U_N) \to D_b = \mathrm{productGap}(b) / 2$ under `Diffusive` and `AsRatio r b`, with $D_\infty = 0$ and $D_b > 0$ for all finite $b > 0$. | [Solution](Solution.lean#L57) |
| [`deleting_names`](Challenge.lean#L215) | Existence and uniqueness of the induced permutation $\sigma \in S_k$ obtained by first positive return along $\pi \in S_N$ to any injection $e : \mathrm{Fin}\thinspace k \hookrightarrow \mathrm{Fin}\thinspace N$. | [Solution](Solution.lean#L63) |
| [`induced_uniform`](Challenge.lean#L217) | Uniform total variation convergence of fixed $k$ induced permutations to $U_k$ (`Tagged r`) under either `Diffusive r` or an auxiliary `Growing r d` sequence. | [Solution](Solution.lean#L66) |
| [`below_diffusion`](Challenge.lean#L219) | Non-vacuity witness `fastRun` satisfying `Growing`, $\beta / \ell^2 \to 0$, and eventually $\beta N / \ell^3 = 1$. | [Solution](Solution.lean#L71) |
| [`canonical_trace`](Challenge.lean#L223) | Proves $B^\top B = I$ for the orbit-sum basis `symBasis` and $\sum_\pi M_g(\pi) = N! \thinspace \mathrm{Tr} \exp(-\beta B^\top H B)$ for all $L, N \in \mathbb{N}$ and $g, \beta \in \mathbb{R}$. | [Solution](Solution.lean#L76) |
| [`ideal_cycles`](Challenge.lean#L228) | Exact cycle-product factorization $M_0(\pi) = \prod_{j \in \mathrm{profile}(\pi)} \sum_{p \in \Lambda} \exp(-j\beta \sum_{a=1}^3 (2 - 2\cos(2\pi p_a / \ell)))$ for $\beta > 0$ (including fixed points). | [Solution](Solution.lean#L82) |
| [`zero_temperature`](Challenge.lean#L232) | Fixed-box cooling limit $\lim_{\beta \to \infty} p_g = U_N$ and `lawAt L N g 0 = equally N` for every $L, N \in \mathbb{N}$ and $g \ge 0$. | [Solution](Solution.lean#L87) |
| [`diffusion_cycles`](Challenge.lean#L235) | Under `Diffusive` (allowing $\beta / \ell^2$ to oscillate), proves uniform convergence $P_2(i, j) \to 1/2$ across distinct pairs and $p^\downarrow \Rightarrow \mathrm{PD}(1)$ in $\ell^1$. | [Solution](Solution.lean#L91) |
| [`K10`](Challenge.lean#L243) | Throughout `Mesoscopic` (including $T = 0$ and bounded $N$), proves uniform total variation convergence $d_{\mathrm{TV}}(\mathcal{L}(\Pi\vert_e), U_k) < \varepsilon$ over all $e : \mathrm{Fin}\thinspace k \hookrightarrow \mathrm{Fin}\thinspace N$. | [Solution](Solution.lean#L100) |
| [`K11_pair`](Challenge.lean#L248) | Throughout `Mesoscopic`, proves uniform convergence $\lvert P_2(i, j) - 1/2 \rvert < \varepsilon$ across all distinct pairs $i \ne j$. | [Solution](Solution.lean#L106) |
| [`K11_ranked`](Challenge.lean#L252) | Throughout `Mesoscopic` with $N \to \infty$, proves weak convergence $p^\downarrow \Rightarrow \mathrm{PD}(1)$ in the $\ell^1$ norm topology for every bounded continuous test function. | [Solution](Solution.lean#L111) |
| [`K12`](Challenge.lean#L258) | Uniform finite-box fixed-tag theorem: for any $(G, \Theta, k, \varepsilon > 0)$, there exist $H, c > 0$ independent of box and tags such that $h \ge H$ and $\log \ell \le c B$ imply $d_{\mathrm{TV}}(\mathcal{L}(\Pi\vert_e), U_k) < \varepsilon$. | [Solution](Solution.lean#L118) |
| [`K12_pair`](Challenge.lean#L263) | Uniform finite-box pair bound: for any $(G, \Theta)$, there exist $H, c > 0$ such that $h \ge H$ and $\log \ell \le c B$ imply $P_2(i, j) \ge 1/4$ for all distinct $i \ne j$. | [Solution](Solution.lean#L124) |
| [`power_example`](Challenge.lean#L269) | Proves $g = 1, N = \ell^2, T = 1/\ell$ ($h = \sqrt{\ell}$, $B = \sqrt{\ell}$) satisfies `Mesoscopic` with $N \to \infty$, $\beta / \ell^2 \to 0$, and lies outside every `Growing` regime. | [Solution](Solution.lean#L131) |
| [`finite_gap`](Challenge.lean#L274) | For every finite $t > 0$, proves summability of $\nu_{n+1}(t) - 1/(n+1)$ and the strict bounds $0 < D_t \le 1 - \exp(-\sum_{n=0}^\infty (\nu_{n+1}(t) - 1/(n+1))) < 1$. | [Solution](Solution.lean#L137) |
| [`thermal_diffusion`](Challenge.lean#L280) | Absolute-temperature diffusive theorem (`DiffusiveAt`, allowing arbitrarily many $T_n = 0$ terms): proves $d_{\mathrm{TV}}(p_g, p_0) \to 0$, and whenever $T_n \ell_n^2 \to c$, recovers both $d_{\mathrm{TV}}(p_g, U_N) \to D_b$ and joint convergence to $Q_{b,k} \otimes \mathrm{PD}(1)$ ($b = \infty$ if $c = 0$, $b = c^{-1}$ if $c > 0$). | [Solution](Solution.lean#L144) |

## Reading the specification

All twenty-two theorems are formulated directly in terms of finite-dimensional
matrix exponentials and traces on $(\mathbb{Z} / (L+3)\mathbb{Z})^3$, with no
external statistical-mechanics axioms.

| Component | Meaning |
| --- | --- |
| [Lattice, Hamiltonian, and named law](Challenge.lean#L18) | `Site`, `Config`, `Perm`, `side`, `contact`, `bonds`, `H`, `mass`, `totalMass`, `law`, `equally`, `tv`, `pairProb`, `sameProb`, `swapCost`, `symBasis`, and `lawAt` define the soft-core Bose–Hubbard trace and its zero-temperature fixed-box limit. |
| [Cycle counts, theta series, and uniform gap](Challenge.lean#L74) | `profile`, `counts`, `theta`, `modeLimit`, `intensityAt`, `means`, `poisson`, `jointPoisson`, `countGap`, `productGap`, and `extraMean` encode short cycle counts and the Poisson comparison laws $Q_{b,k}$. |
| [Ranked cycle masses and GEM / PD(1)](Challenge.lean#L101) | `Masses` ($\ell^1$), `ranked`, `pack`, `sortMass`, `fractions`, `recorded`, `uniforms`, `sticks`, `gem`, `pd`, and `PDmean` construct $\mathrm{PD}(1)$ on $\ell^1$ via infinite product measure on $[0, 1]^\mathbb{N}$. |
| [Induced permutations and dilute regimes](Challenge.lean#L130) | `Arc`, `Induces`, `deletedLaw`, `Run`, `Diffusive`, `AsRatio`, `Tagged`, `Growing`, `InWindow`, `Mesoscopic`, `DiffusiveAt`, `fastRun`, and `powerRun` encode first-return deletion and the diffusive and mesoscopic windows. |

An independent deterministic rational verification script
[`scripts/examples.py`](scripts/examples.py) (with zero Lean imports and no
randomization) checks all $46,080$ permutation/subset pairs at $N = 6$ (exact
uniform deletion, conjugacy-class weights, and exact variance $(1 - P_2)(1/k - 1/N)$
on each of the $11$ classes), the exact determinantal missed-set identity on
$N = 6$ with $3$ colors across all orbits (including singular and fractional
determinants), and rigorous rational Taylor enclosures of width $< 10^{-20}$
for $P_2$ on the $3^3$ torus at $N = 2$, $g \in \lbrace 0, 1 \rbrace$,
$\beta \in \lbrace 1/2, 9 \rbrace$ (overlapping the independent Fourier trace
for $g = 0$).

## How the proof works

The formal proof builds on 13 adapted foundational Bose–Hubbard modules in
[`BH/`](BH/) and 352 new modules in [`Gas/`](Gas/), structured around two main
arguments:

1. **Short closed cycles and uniform swap contraction at diffusion time.**
   For bounded diffusion ratios $\beta / \ell^2 \in [D^{-1}, D]$, comparing
   the full symmetric projector $P$ against the zero-mode tag projector $Q$
   via an orbit-by-orbit quadratic bound $N \lVert (P - Q) v \rVert^2 \le k \langle v, J v \rangle$
   and two-sided thermal tangent inequalities for approximate eigenoperators
   yields uniform convergence of prescribed closed $k$-particle events to the
   unnormalized free twisted trace ([`Gas/Closed.lean`](Gas/Closed.lean#L18)).
   For arbitrarily large $\beta / \ell^2$, a subadditive swap-defect functional
   $S(x, y; q) = (\lvert x - y \rvert - q(x + y))_+$ contracts exponentially
   across diffusive blocks ([`Gas/Cold.lean`](Gas/Cold.lean#L52)), extending
   closed-cycle comparison uniformly to all $\beta / \ell^2 \ge D^{-1}$
   ([`Gas/UniformShort.lean`](Gas/UniformShort.lean#L28)).
2. **Two-path second-moment smoothing, total variation lifting, and joint $Q_{b,k} \otimes \mathrm{PD}(1)$ convergence.**
   For aligned switches joining distinct long cycles of equal step offsets, a
   clipped two-path resampling ratio and positivity of $(\sum_{j \in J} Z_j)^2$
   yield a central conjugacy-class comparison bound
   $s \lvert p_{\pi j} - p_\pi \rvert \le A(p_\pi + p_{\pi j}) + s A(b_\pi + b_{\pi j})$
   with an exceptional measure of total mass $O(\ell^{-m})$
   ([`Gas/Smoothing.lean`](Gas/Smoothing.lean#L76)). Absorbing all cycles
   longer than a cutoff $K$ into a single long cycle reduces the full $S_N$
   total variation distance to bounded tests on $(C_1, \dots, C_K)$ plus an
   error vanishing as $N, \ell \to \infty$ followed by $K \to \infty$
   ([`Gas/Lift.lean`](Gas/Lift.lean#L73)), proving `B13`, `distance_from_uniform`,
   and—via finite short-cycle reweighting of the uniform permutation law
   ([`Gas/FiniteChange.lean`](Gas/FiniteChange.lean#L25))—the joint limit
   `short_long` and absolute-temperature extension `thermal_diffusion`.
3. **Finite-box pair bound, local repulsive marking, and determinantal routing below diffusion time.**
   Time-averaged two-path exchange over two intervals of length $\ell^2 / 2$
   gives the quantitative finite-box bound `two_names`
   ([`Gas/Limit.lean`](Gas/Limit.lean#L84), [`Gas/Pair.lean`](Gas/Pair.lean#L35)).
   In the mesoscopic window $h = (g\rho)^{-1/2} \to \infty$,
   $\log \ell = o(\rho h^3)$, a two-wing path disintegration from a common face
   ([`Gas/CommonFace.lean`](Gas/CommonFace.lean#L103)), exponential upper and
   lower tails for local occupation and single-path excess costs
   ([`Gas/SoftTail.lean`](Gas/SoftTail.lean#L23),
   [`Gas/WingBound.lean`](Gas/WingBound.lean#L72)), and an alternating
   inclusion–exclusion marking law without independence assumptions
   ([`Gas/ZTelescope.lean`](Gas/ZTelescope.lean),
   [`Gas/Thick.lean`](Gas/Thick.lean#L30)) produce left and right local
   within-cell permutation symmetries ([`Gas/Sew.lean`](Gas/Sew.lean#L16)).
   Conditioning on the path configuration, an exact averaged-row determinant
   identity for the set of cycles missing a root cell
   ([`Gas/DetLaw.lean`](Gas/DetLaw.lean#L70)), rank-one updates driven by the
   uniform three-dimensional cubic torus resistance bound
   ([`Gas/CubicResistance.lean`](Gas/CubicResistance.lean#L52),
   [`Gas/DetTail.lean`](Gas/DetTail.lean#L19)), and two-stage recovery of
   unmarked excursions ([`Gas/ReadMarks.lean`](Gas/ReadMarks.lean#L32)) control
   transposition discrepancies on every fixed $k$-tuple (`K12`, `K10`). Boxes
   with bounded $\ell / h \le R$ are closed uniformly by combining the growing
   diffusion window with fixed-population cooling ([`Gas/Narrow.lean`](Gas/Narrow.lean#L78)).
4. **From uniform $k$-samples to $P_2 \to 1/2$ and $\mathrm{PD}(1)$ without short-cycle limits.**
   For any central law on $S_N$, the exact empirical cycle-fraction variance
   $\mathbb{E} \sum_v (q_v - p_v)^2 = (1 - P_2)(1/k - 1/N)$
   ([`Gas/ShareVariance.lean`](Gas/ShareVariance.lean#L66)) combined with a
   cutoff bound on short empirical cycles
   ([`Gas/SampleDistance.lean`](Gas/SampleDistance.lean#L41)) controls
   $\mathbb{E} \lVert q^\downarrow - p^\downarrow \rVert_1$, turning uniform
   fixed $k$ deletion into `K11_pair`, `K11_ranked`, and `diffusion_cycles`.

See [docs/Proof.md](docs/Proof.md) for a self-contained mathematical overview
and [docs/Modules.md](docs/Modules.md) for the complete 22-theorem index,
module dependency map, and upstream provenance.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Full Gibbs measure vs. permutation marginal:** `B13` compares the named
  permutation marginals $p_g$ and $p_0$ on $S_N$, not the full joint position
  and trajectory Gibbs measures in total variation.
* **Subdiffusive full-group uniformity and fixed-parameter thermodynamic limits:**
  we do not prove total variation convergence of the full $N$-particle
  permutation law throughout the subdiffusive mesoscopic window, nor a
  fixed-positive-density, fixed-positive-coupling, fixed-positive-temperature
  thermodynamic limit.
* **Explicit thresholds in `K12` and separate thermodynamic observables:**
  the thresholds $H, c > 0$ in `K12` and `K12_pair` are existential rather than
  explicitly evaluated, and separate Bose–Einstein condensation, superfluid
  stiffness, and optical Drude weight bounds are treated in
  [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean).

Background references consulted for context (no external result is assumed as a
logical axiom):

* **R. P. Feynman (1953)**, *Atomic Theory of the λ Transition in
  Helium*, Phys. Rev. **91**, 1291–1301
  ([DOI](https://doi.org/10.1103/PhysRev.91.1291)).
* **J. F. C. Kingman (1975)**, *Random discrete distributions*, J. R. Stat.
  Soc. B **37**, 1–15
  ([DOI](https://doi.org/10.1111/j.2517-6161.1975.tb01024.x)).
* **M. P. A. Fisher, P. B. Weichman, G. Grinstein, and D. S. Fisher (1989)**,
  *Boson localization and the superfluid-insulator transition*, Phys. Rev. B
  **40**, 546–570 ([DOI](https://doi.org/10.1103/PhysRevB.40.546)).
* **A. Sütő (1993, 2002)**, *Percolation transition in the Bose gas*, J. Phys.
  A: Math. Gen. **26**, 4689–4710
  ([DOI](https://doi.org/10.1088/0305-4470/26/18/031)); *Percolation
  transition in the Bose gas: II*, J. Phys. A: Math. Gen. **35**, 6995–7002
  ([DOI](https://doi.org/10.1088/0305-4470/35/33/303)).
* **R. Arratia, A. D. Barbour, and S. Tavaré (2003)**, *Logarithmic
  Combinatorial Structures: A Probabilistic Approach*, EMS Monographs in
  Mathematics ([DOI](https://doi.org/10.4171/000)).
* **O. Schramm (2005)**, *Compositions of random transpositions*, Israel J.
  Math. **147**, 221–243 ([DOI](https://doi.org/10.1007/BF02785366)).
* **D. Ueltschi (2006)**, *Relation between Feynman Cycles and Off-Diagonal
  Long-Range Order*, Phys. Rev. Lett. **97**, 170601
  ([DOI](https://doi.org/10.1103/PhysRevLett.97.170601)).
* **V. Betz and D. Ueltschi (2009, 2011)**, *Spatial Random Permutations and
  Infinite Cycles*, Commun. Math. Phys. **285**, 469–501
  ([DOI](https://doi.org/10.1007/s00220-008-0584-4)); *Spatial random
  permutations and Poisson–Dirichlet law of cycle lengths*, Electron. J.
  Probab. **16**, 1173–1192 ([DOI](https://doi.org/10.1214/EJP.v16-901)).
* **S. Grosskinsky, A. A. Lovisolo, and D. Ueltschi (2012)**, *Lattice
  permutations and Poisson–Dirichlet distribution of cycle lengths*, J. Stat.
  Phys. **146**, 1105–1121 ([DOI](https://doi.org/10.1007/s10955-012-0450-9)).
* **K. Misaki (2026)**, *Bose–Einstein Condensation, Superfluid Stiffness, and
  Optical Drude Weight in the Three-Dimensional Bose–Hubbard Model*, companion
  Lean 4 formalization
  [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
  ([Zenodo](https://doi.org/10.5281/zenodo.25576090)).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.12+ (and `bubblewrap` plus
Palomar's `con-ron` on Linux for [`scripts/compare.sh`](scripts/compare.sh)).
Offline manifest and exact finite-example checks require only Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
python3 -B scripts/examples.py
```

For full verification on a Linux x86-64 host, fetch the pinned Mathlib cache
once and run a single clean pass (which ends by invoking `scripts/compare.sh`):

```sh
export PATH="/opt/palomar/bin:$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0 GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```

[`scripts/verify.sh`](scripts/verify.sh) runs [`scripts/check.py`](scripts/check.py)
to audit metadata, canonical Apache-2.0 text, pinned dependencies, `module`
headers, file-size and line-count limits, prohibited tokens, and import-graph
reachability; rebuilds all 367 buildable modules (`Challenge`, `Solution`, 13
`BH/` modules, and 352 `Gas/` modules) from source with zero warnings outside
the 22 `Challenge.lean` slots; checks [`Axioms.lean`](Axioms.lean), an
independent namespace restatement, [`scripts/Interface.lean`](scripts/Interface.lean)
(all 7,247 local declarations in `Solution` and 65 named model declarations in
`Challenge`), and [`scripts/examples.py`](scripts/examples.py); and finishes with
[`scripts/compare.sh`](scripts/compare.sh), which enables
`con-ron --jobs=2 --verified` in a temporary config (keeping
[comparator.json](comparator.json) free of `external_kernels`) so both
`con-ron` (67,941 exported declarations) and Lean's default kernel independently
accept all 22 targets. See [docs/Verification.md](docs/Verification.md) for
measured timings, memory usage, input fingerprints, and logs.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. Thirteen
foundational `BH/` modules are reused or adapted from the author's companion
Apache-2.0 repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25576090)): five (`BH/Model.lean`,
`BH/Equilibrium.lean`, `BH/TwoTime.lean`, `BH/KineticControl.lean`,
`BH/Sectors.lean`) match upstream verbatim, while the remaining eight extract
and adapt finite-volume path, walk, insertion, and local-density lemmas. All
352 `Gas/` modules, `Challenge.lean`, and `Solution.lean` are new to this
repository. The checks recorded here constitute a local self-assessment rather
than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check once the repository is public.
