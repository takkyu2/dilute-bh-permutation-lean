# Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This document summarizes the mathematical architecture of the formal proofs in
[`Gas/`](../Gas/) and [`BH/`](../BH/). Throughout, $\ell = L + 3 \ge 3$ denotes
the torus side length (`side L` in Lean), $\rho = N / \ell^3$ the particle
density, and $S_N$ the symmetric group on $\lbrace 0, \dots, N-1 \rbrace$. For
an injection $e : \mathrm{Fin}\thinspace k \hookrightarrow \mathrm{Fin}\thinspace N$,
we distinguish two observables:

* **Prescribed closed cycles:** the event $\forall i,\thinspace \pi(e(i)) = e(\sigma(i))$,
  requiring no unmarked particle to enter the cycle; used to compute mixed
  binomial moments of short cycle counts.
* **Induced permutation by deletion:** the unique $\sigma \in S_k$ obtained by
  following each $e(i)$ along $\pi$ to its first positive return to
  $\mathrm{range}(e)$ ([`deleting_names`](../Challenge.lean#L215),
  [`unique_induced`](../Gas/Deletion.lean#L26)); cycles hitting a single tag
  yield fixed points, and cycles missing all tags are deleted.

## 1. Closed cycles at bounded diffusion ratios

For fixed $k \in \mathbb{N}$, $D \ge 4096$, and $\varepsilon > 0$,
[`Dilute.closed_limit`](../Gas/Closed.lean#L18) proves that whenever
$\ell \ge 2 D^4$, $0 \le g \le D$, $g N \le D \ell$,
$\ell^2 / D \le \beta \le D \ell^2$, and $N$ is sufficiently large depending
on $(k, D, \varepsilon)$,

$$
\left\lvert \frac{N!}{(N-k)!} \Pr_g\bigl[\forall i,\thinspace \Pi(e(i)) = e(\sigma(i))\bigr] - \mathrm{Tr}\bigl(U_\sigma e^{-\beta H_k(0)}\bigr) \right\rvert \le \varepsilon
$$

uniformly over all injections $e$ and all $\sigma \in S_k$ (without assuming an
upper bound on $\rho$). Here the right-hand side is the unnormalized free
twisted trace on $k$ particles.

Let $P$ be the full symmetric projection on $\Lambda^N$, $Q$ the projection
placing all $k$ tagged coordinates in the constant mode, $P_b$ symmetrization
over the remaining $N - k$ bath names, $T = e^{-\beta H} P_b$, and
$Z = \mathrm{Tr}(e^{-\beta H} P)$. [`Gas/Specified.lean`](../Gas/Specified.lean)
identifies the first term on the left with $Z^{-1} \mathrm{Tr}(U_\sigma T)$.
Working in a real orthonormal one-particle basis starting with the constant
mode, [`Gas/Orbit.lean`](../Gas/Orbit.lean)–[`Gas/Projector.lean`](../Gas/Projector.lean)
prove the orbit-by-orbit quadratic bound

$$
N \lVert (P - Q) v \rVert^2 \le k \langle v, J v \rangle
\qquad (P_b v = v),
$$

where $J$ counts excited modes across all $N$ particles. Writing
$\langle A, B \rangle_T = Z^{-1} \mathrm{Tr}(T A^{\dagger} B)$, any uniformly bounded
tag-position multiplier $M$ commutes with the bath excitation projections and
changes the tag count by at most $k$, giving $\lVert (P - Q) M \rVert_T = o(1)$
from the finite-temperature depletion bound
([`Gas/Multiplier.lean`](../Gas/Multiplier.lean)–[`Gas/Selection.lean`](../Gas/Selection.lean)).

For a real free eigenfunction $f$ of eigenvalue $\mu$ with multiplier $M = M_f$,
set $B = \beta([H, M] - \mu M)$, $W = M P$, and $w = e^{-\beta \mu}$. Convexity
of the exponential yields the two-sided thermal tangent bound
([`Gas/Tangent.lean`](../Gas/Tangent.lean))

$$
w \lVert W \rVert_T^2 - w \langle W, B P \rangle_T
  \le \lVert W^{\dagger} \rVert_T^2
  \le w \lVert W \rVert_T^2 - \langle (B P)^{\dagger}, W^{\dagger} \rangle_T.
$$

Since $B Q = 0$, the two error terms rewrite as
$\langle B^{\dagger} M P, P - Q \rangle_T$ and $\langle B^{\dagger}, (P - Q) M \rangle_T$,
controlled uniformly on every bounded energy window $\beta \mu \le R$ by the
tag kinetic energy $Z^{-1} \mathrm{Tr}(T(1 + \beta K_{\mathrm{tag}}))$.
Combining this with $Q M^2 Q = \overline{f^2} Q$ yields
$\lVert Q M \rVert_T^2 = w \overline{f^2} + o(1)$
([`Gas/OneMode.lean`](../Gas/OneMode.lean)). Polarization within each
eigenspace reconstructs the reduced twisted trace on modes $\beta \mu \le R$
([`Gas/CrossModes.lean`](../Gas/CrossModes.lean),
[`Gas/Reconstruct.lean`](../Gas/Reconstruct.lean)), while the high-energy tail
$\beta \mu > R$ is bounded by $O(R^{-1})$ via $\beta K_{\mathrm{tag}}$ and
the free half-time trace ([`Gas/ModeTail.lean`](../Gas/ModeTail.lean)),
choosing $R$ before the threshold on $N$.

## 2. Uniform swap contraction at arbitrarily large diffusion ratios

To remove the upper bound on $\beta / \ell^2$, define
$S(x, y; q) = (\lvert x - y \rvert - q(x + y))_+$ and, for a transposition $s$
and nonnegative matrix $A$, $D_q(A)(X, Y) = S(A(X, Y), A(X, Y s); q)$. Whenever
$B$ is invariant under simultaneous relabeling, entrywise concatenation obeys
([`Gas/Swing.lean`](../Gas/Swing.lean), [`Gas/SwingMat.lean`](../Gas/SwingMat.lean))

$$
D_{q r}(A B) \le D_q(A) B + A D_r(B)
\qquad (0 \le q, r \le 1).
$$

On a single block $K$ of length $\ell^2 / (2 D)$, the two-path exchange
estimate yields $K(X, Y s) \le R K(X, Y) + B(X, Y s)$ with $R = R(D, m) \ge 1$,
giving $D_q(K)(X, Y) \le B(X, Y) + B(X, Y s)$ for $q = 1 - 1/R < 1$. Iterating
across $j$ disjoint blocks and summing over all permutations yields, after
taking the continuous-time mesh limit ([`Dilute.Regime.cool`](../Gas/Cold.lean#L52)),

$$
\sum_{\pi \in S_N} S(p_\pi, p_{\pi s}; q^j) \le 2 j \thinspace \mathrm{lossFactor}(D) \thinspace \ell^{-m}.
$$

Any two permutations in $S_k$ differ by at most $k$ transpositions, and the
average of $(N)_k \Pr_g(\Pi e = e \sigma)$ over $\sigma \in S_k$ is $1$.
Taking $m = 3k + 1$, choosing $j$ from the target precision $\varepsilon$, and
using $N \le 2 \ell^3$ drives $(N)_k \Pr_g(\Pi e = e \sigma) \to 1$ uniformly
for $\beta \ge j \ell^2$ ([`Gas/ColdLimit.lean`](../Gas/ColdLimit.lean)).
Joining this with Section 1 yields
[`Dilute.named_compare`](../Gas/UniformShort.lean#L28):
$(N)_k \lvert \Pr_g(E) - \Pr_0(E) \rvert \le \varepsilon$ uniformly over the
full regime $\beta D \ge \ell^2$, $N \le 2 \ell^3$.

## 3. Two-path second-moment smoothing on long cycles

Write $P_\pi(F)$ for the path-integral thermal trace at permutation $\pi$ with
observable $F$ (normalized by the total partition function), and $p_\pi = P_\pi(1)$.
Let $a(x, y, u)$ bound the contact cost of a free bridge between $x$ and $y$
against an external trajectory $u$. Static exponential-moment bounds control
both $\sum_i a(x, y, w_i) \le K + B$ and $\sum_i a(X_i, Y_i, u) \le K + B$
uniformly in $(x, y, u)$ with a nonnegative path-dependent excess $B$ whose
total trace $\sum_\pi P_\pi(B)$ is $O(\ell^{-m})$ for any fixed $m$
([`Gas/Spill.lean`](../Gas/Spill.lean),
[`Gas/Integrated.lean`](../Gas/Integrated.lean),
[`Gas/Overrun.lean`](../Gas/Overrun.lean)).

For a transposition $j$, integrate out only the two trajectories involved in
$j$, writing $z_j$ for the unswapped two-path partition function and $z_j'$ for
the swapped one. On $\lbrace B \le 1 \rbrace$ both are bounded below by a
constant $d > 0$ via the free bridge and Jensen's inequality; set
$r_j = z_j' / \max(z_j, d)$ and $Z_j = 1 - r_j$
([`Gas/Panel.lean`](../Gas/Panel.lean), [`Gas/Clip.lean`](../Gas/Clip.lean)).
Then $P_\pi(Z_j) = p_\pi - p_{\pi j} + O(P_{\pi j}(B))$. For any disjoint
transposition $l$, dropping only the repulsion with $j$ yields $Z_l^{(-j)}$
independent of $j$'s paths and swap, with $\lvert Z_l - Z_l^{(-j)} \rvert$
bounded by the interaction cost between $l$'s endpoints and $j$'s two paths
([`Gas/Omit.lean`](../Gas/Omit.lean), [`Gas/Stable.lean`](../Gas/Stable.lean)).

Given $s$ disjoint aligned switches $J$ advancing step-by-step along two
distinct cycles, $\pi j$ lies in a single merged conjugacy class for every
$j \in J$, while $\pi j l$ returns to the conjugacy class of $\pi$ for every
$j \ne l$ ([`Gas/Aligned.lean`](../Gas/Aligned.lean)). Letting $p, p'$ and
$b, b'$ be the central permutation and excess weights on the two classes,
$P_\pi(Z_j Z_l) = 2(p - p') + \text{error}$ for $j \ne l$, so positivity of
$P_\pi((\sum_{j \in J} Z_j)^2) \ge 0$ (and the reverse direction) implies
$s \lvert p_{\pi j} - p_\pi \rvert \le A (p_\pi + p_{\pi j}) + s A (b_\pi + b_{\pi j})$
with $\sum_\pi b_\pi \le \mathrm{lossFactor}(D) \ell^{-m}$. Passing to the
fixed-volume continuous-time limit via finite-dimensional compactness of the
exceptional measure ([`Gas/Regular.lean`](../Gas/Regular.lean)) yields
[`Dilute.Regime.regular`](../Gas/Smoothing.lean#L76).

## 4. Lifting to total variation, uniform gap, and joint $Q_{b,k} \otimes \mathrm{PD}(1)$

Represent a central law on $S_N$ by its density $F(M) = N! \thinspace p(\pi)$
on cycle-length partitions $M \vdash N$ with respect to the uniform class
weights $w(M) = \prod_i i^{-m_i} (m_i!)^{-1}$ (including fixed points $m_1$),
writing $E_N$ for expectation under $w$. Then $E_N \lvert F - P \rvert = 2 d_{\mathrm{TV}}(p, q)$.

Using the exact removal identity $E_N[j m_j F] = E_{N-j}[F(j + U)]$, the
aligned-switch bound with constant $A$ and residual density $G$ ($E_N G \le \delta$)
controls the cumulative long-cycle merge cost $T(M) = \sum_{j > K} m_j / (j+1)$
by $E_N[T F] \le (2A + N\delta)/(K+1) + 4/N$. Absorbing all cycles of length
$> K$ into one long cycle produces a target partition $M^{\ast}$ determined solely
by the short counts $(m_1, \dots, m_K)$ and $N$. All intermediate partitions
have the form $j + U$ with $U \le M$, so the accumulated residual is bounded by
$B(M) = \sum_{j=1}^N \sum_{U \le M,\thinspace U \vdash N-j} G(j + U)$ with
$E_N B \le N E_N G$. Iterating the two-sided comparison on $\lbrace 16 A T \le 1 \rbrace$
gives

$$
\lvert F(M) - \mathbf{1}_{16 A T \le 1} F(M^{\ast}) \rvert
  \le 16 A T(M) F(M) + 16 A N B(M) =: D_F(M),
$$

and testing with $f = \mathrm{sgn}(F(M^{\ast}) - P(M^{\ast}))$ yields
([`Dilute.full_bound`](../Gas/Lift.lean#L73))

$$
E_N \lvert F - P \rvert \le E_N[f(F - P)] + 2 E_N(D_F + D_P).
$$

With $m > 6$ and $N \le 2 \ell^3$, the error $E_N(D_F + D_P)$ vanishes when
$N, \ell \to \infty$ precedes $K \to \infty$.

By conjugacy invariance and dominated convergence for the centered 3D Fourier
mode sums ([`Gas/Continuum.lean`](../Gas/Continuum.lean),
[`Gas/Factorial.lean`](../Gas/Factorial.lean)), the closed-cycle limit of
Sections 1–2 gives convergence of all mixed binomial moments whenever
$\beta / \ell^2 \to b \in (0, \infty]$:

$$
\mathbb{E}_g \prod_{j=1}^k \binom{C_j}{v_j}
  \longrightarrow \prod_{j=1}^k \frac{\nu_j(b)^{v_j}}{v_j!}.
$$

Truncated binomial inversion
with an explicit nonnegative tail bound
([`Gas/Inversion.lean`](../Gas/Inversion.lean),
[`Gas/CountLimit.lean`](../Gas/CountLimit.lean#L47)) converts this to
pointwise convergence of short-count probabilities to $Q_{b,k}$. Compactness of
$(\beta / \ell^2)^{-1} \in [0, 1/b_0]$ removes the ratio-limit hypothesis to
give `B13` ([`Gas/B13.lean`](../Gas/B13.lean#L67)). Comparing against $P \equiv 1$
proves $d_{\mathrm{TV}}(p_g, U_N) \to D_b = \mathrm{productGap}(b) / 2$
([`Gas/UniformGap.lean`](../Gas/UniformGap.lean#L60)); for finite $b > 0$,
$\theta(b) > 1$ gives $D_b > 0$ already on $\lbrace C_1 = 0 \rbrace$, while
$0 \le \nu_j(b) - 1/j \le (\theta(b) - 1) e^{-4\pi^2 b (j-1)}$ yields
$Q_{b,K}(v) \ge e^{-s_b} Q_{\infty,K}(v)$ pointwise and hence
$D_b \le 1 - e^{-s_b} < 1$ ([`Gas/PoissonOverlap.lean`](../Gas/PoissonOverlap.lean#L112)).

For the joint limit `short_long`, [`Gas/PD.lean`](../Gas/PD.lean#L40) and
[`Gas/PDsupport.lean`](../Gas/PDsupport.lean#L49) construct $\mathrm{PD}(1)$
as the pointwise $\ell^1$ limit of ranked GEM(1) sticks $G_r(u)$ with
$\lVert \mathrm{pd}(u) \rVert_1 = 1$ a.s. Under the uniform law $U_N$,
$\lvert E_N f(p^\downarrow) - \mathbb{E} f(G_r) \rvert \le C 2^{-r} + 2 C r / N$
for $C$-Lipschitz $f \in [0, 1]$ ([`Gas/UniformPD.lean`](../Gas/UniformPD.lean#L43)),
and inserting $m$ fixed short-cycle names perturbs $p^\downarrow$ by at most
$2m/N$ in $\ell^1$, yielding asymptotic independence of $(C_1, \dots, C_k)$ and
$p^\downarrow$ under $U_N$ ([`Gas/UniformJoint.lean`](../Gas/UniformJoint.lean)).
Approximating the interacting density $F_N$ in $L^1(U_N)$ by the finite
short-cycle density

$$
\mathbf{1}_{v \in S} \frac{Q_{b,K}(v)}{Q_{\infty,K}(v)}
$$

([`Gas/FiniteChange.lean`](../Gas/FiniteChange.lean#L25)) transfers joint weak
convergence to $Q_{b,k} \otimes \mathrm{PD}(1)$ on $\mathbb{N}^k \times \ell^1$
([`Dilution.F1`](../Gas/PDsupport.lean#L74)).

To include arbitrarily many $T_n = 0$ entries in `thermal_diffusion`,
[`Gas/ZeroTemp.lean`](../Gas/ZeroTemp.lean#L30) proves fixed-box convergence
$p_g \to U_N$ as $\beta \to \infty$, while
[`Gas/ThermalRun.lean`](../Gas/ThermalRun.lean) replaces each $T_n = 0$ term by
a positive-temperature representative $\beta_n = (n+1) \ell_n^2$ whose TV
distance to $U_{N_n}$ vanishes whenever $T_n \ell_n^2 \to 0$
([`Gas/ThermalLimit.lean`](../Gas/ThermalLimit.lean#L70)).

## 5. Finite-box pair bound

For $\ell \ge 16$, $\beta \ge \ell^2$, $g \ge 0$, and distinct $i \ne j$, right
multiplication by the transposition $(i\thinspace j)$ joins distinct cycles
([`Gas/Join.lean`](../Gas/Join.lean)). Exchanging bridges across two intervals
of length $\ell^2 / 2$, averaging kinetic and contact charges over all
permutations, and passing to the continuous-time limit yields for every
$r \in \mathbb{R}$ ([`continuous_join`](../Gas/Limit.lean#L84))

$$
N (1 + r - 0.02 - 2.02 g)
  \le 2 N e^r P_2 + 4.04 g N \left(1 + \frac{3 N}{4 \ell} (A + 1.006)\right),
\qquad A = \frac{g N}{\ell}.
$$

Choosing $r = 0.02 + 3(2.1 g + 1.5 A(1 + A))$ yields
$P_2 \ge \tfrac{1}{2} e^{-r}$ ([`pair_lower`](../Gas/Pair.lean#L35)).

## 6. Mesoscopic two-wing marking and determinantal routing

In the mesoscopic window $0 < g \le G$, $0 < \rho \le 2$, $0 \le T \le \Theta g \rho$,
$h = (g\rho)^{-1/2}$, $B = \rho h^3 = h / g$, set $D = \max(10^6, G, \Theta)$
and first treat large boxes $\ell / h \to \infty$ with $\log \ell = o(B)$.

**Two-wing disintegration and exponential tails.**
Set $\tau = (h / D)^2$, let $P_n$ be the discrete-time transfer matrix on
length $2\tau$ (mesh $\tau / n$), and let $U_n = P_n e^{-(\beta - 8\tau) H} P_n$.
Disintegrating the thermal trace at a common face $X$ assigns to pairs of
outward path families $(w, v)$ the weight
$W_n(w) W_n(v) U_n(v_{\mathrm{end}}, w_{\mathrm{end}} \circ \pi)$
([`sheet_total`](../Gas/CommonFace.lean#L103)). All estimates are formulated on
the `Filter.curry` filter [`Gas/Trials.lean`](../Gas/Trials.lean), fixing each
box before taking the mesh $n \to \infty$. Canonical sector comparisons prove a
uniform chemical-potential upper bound $D^{12} g\rho$
([`Gas/BulkInsert.lean`](../Gas/BulkInsert.lean#L45)), local occupation upper
bound $D^{17} \rho$ ([`Gas/BulkDensity.lean`](../Gas/BulkDensity.lean#L90)),
and heat-kernel lower bound $\rho / D^{450}$
([`Gas/BulkLower.lean`](../Gas/BulkLower.lean#L75)). Exponential-moment tests
yield upper and lower occupation tails $e^{-b B}$
([`Gas/SoftTail.lean`](../Gas/SoftTail.lean#L23)) and a single-wing additive
functional bound ([`wing_test`](../Gas/WingBound.lean#L72))

$$
\sum_{\mathrm{paths}} \mathrm{weight} \cdot \exp\!\left(\sum_i f(w_i)\right)
  \le 6(N+1) Z \exp\bigl(s \thinspace \mathrm{wingExponent}(D) B\bigr)
$$

whenever the weighted free-walk mass `feeMass` is at most
$s h^3 / \mathrm{wingPrice}(D)$. Since $N \le 2 \ell^3$ and $\log \ell = o(B)$,
polynomial prefactors are absorbed by $e^{-b B}$, proving that outside an
exponentially small event every center simultaneously has at least $c_0 B$
particles in an inner ball, at most $d B$ in an outer ball, and at most
$\eta B$ unusable paths (from crowding, large displacement, or external
contact) ([`Gas/Useful.lean`](../Gas/Useful.lean)).

**Repulsive marking without independence.**
Two staggered periodic cubic partitions $x, y$ (handling an incomplete final
slab so no divisibility of $\ell$ is needed; [`Gas/Cells.lean`](../Gas/Cells.lean))
ensure that each adjacent cell pair $(z, z')$ with $z' = z$ or
$z' = z + \hat{e}_a$ contains an inner ball. On an admissible isolated
selection $I$ determined by testing only its exterior
([`Gas/Select.lean`](../Gas/Select.lean)), with interacting sub-partition
functions $Z(S)$ for $S \subset I$ and $b = 4 t_0$, the alternating residuals

$$
R(S) = \sum_{J \subset S} (-b)^{\lvert J \rvert} Z(S \setminus J)
$$

are proved strictly positive by row-by-row telescoping
([`Gas/ZRows.lean`](../Gas/ZRows.lean),
[`Gas/ZTelescope.lean`](../Gas/ZTelescope.lean)). Thus
$\Pr(T) = b^{\lvert T \rvert} R(I \setminus T) / Z(I)$ defines an exact random
subset with uniformly positive conditional odds
$b \Pr(T) \le C \Pr(T \cup \lbrace i \rbrace)$
([`Gas/MarkLaw.lean`](../Gas/MarkLaw.lean)). Averaging over auxiliary fair
coins gives the exponential supply bound
$\mathbb{E}[e^{-\lvert I_0 \cap T \rvert}] \le e^{-s \lvert I_0 \rvert}$
for any usable subset $I_0$ ([`from_solo`](../Gas/Thick.lean#L30)).
Rewiring marked bridges within cells preserves the maximal selection and
forward/reverse balance ([`Gas/RewireSelect.lean`](../Gas/RewireSelect.lean),
[`Gas/Transport.lean`](../Gas/Transport.lean)), yielding independent left
($T$, preserving $x$-color) and right ($U$, preserving $y$-color) swap
symmetries ([`TwoSided`](../Gas/Sew.lean#L16)).

**Determinantal missed-cycle bound and 3D resistance.**
Given a finite set $I = R \sqcup S$ with root set $R$, colors $c : S \to V$,
and nonnegative permutation weights $w(\pi)$ invariant under right
within-color transpositions on $S$, let $M(\pi)$ be the union of cycles
contained in $S$, and $Z_i \in R \cup \lbrace \bot \rbrace$ the first root
reached from $i$. Row expansions of $\det(I - 1_K P_\pi)$ and within-color
symmetry convert the indicator of $\lbrace M = K \rbrace$ into an exact
averaged-row determinant ([`missed_law`](../Gas/DetLaw.lean#L70)):

$$
\mathbb{P}(M = K) = \mathbb{E}\bigl[\mathbf{1}_{\pi K = K} \det A(\mathbf{1})\bigr],
\qquad
\det A(\mathbf{1}) \ge 0.
$$

Whenever the surviving Dirichlet form controls each color $v \in J$ by

$$
\lvert D_v \rvert y_v^2 \le C \mathcal{E}_\pi(u)
\qquad (\lvert K_v \rvert < r),
$$

rank-one determinant updates ([`factor`](../Gas/DetResistance.lean#L65)) handle
both invertible and singular $A(q)$ and yield the exponential tail

$$
\mathbb{P}(\exists v \in J,\thinspace M_v \ge r) \le \lvert J \rvert e^{-b r},
\qquad
b = \log\bigl(1 + (4C + 1)^{-1}\bigr)
$$

([`tail`](../Gas/DetTail.lean#L19)).
On the two-layer cubic cell graph with vertices $A_x, B_x$ and root $A_0$, the
uniform three-dimensional torus resistance inequality

$$
\lvert a_y - a_z \rvert^2 \le 4 \sum_{j, x} (a_{x + \hat{e}_j} - a_x)^2
$$

([`resistance3`](../Gas/CubicResistance.lean#L52)) supplies the required
constant $C = 98 d / (m - r)$ ([`prepared`](../Gas/ChannelBound.lean#L42)).
A single-swap collision bound turns $\mathbb{E} M_v$ into a bound on the
maximum multiplicity $P_{\mathrm{marked}}$ of any destination among right-marked
names ([`peak_bound`](../Gas/PeakBound.lean#L82),
[`peak`](../Gas/PaintCapacity.lean#L77)).

**Recovery of all names and closure of bounded $\ell / h$.**
Because the destination map $Z_i$ depends only on $(X, T, \pi)$ before drawing
the right marks $U$, applying $\mathbb{E}\lvert I_0 \cap U \rvert \ge s \lvert I_0 \rvert$
to the largest preimage recovers all names, including cycles with no marked
names, via

$$
P_{\mathrm{all}} \le \eta N + s^{-1} \mathbb{E}_U P_{\mathrm{marked}}
$$

([`recover`](../Gas/ReadMarks.lean#L32)). For any fixed $k$-injection $e$,
swapping outgoing edges at distinct first-hit roots multiplies the induced
permutation by a transposition ([`same`](../Gas/RootLaw.lean#L40)), so the
transposition discrepancy is bounded by $7(k + k^2)\eta$ after taking $n \to \infty$
([`mean_bound`](../Gas/RouteMean.lean#L31),
[`long_step`](../Gas/LongTags.lean#L54)). Choosing $\eta$ from $(k, \varepsilon)$
yields uniform thresholds for $\ell / h \ge R$
([`threshold`](../Gas/UniformScale.lean#L17)). For $\ell / h \le R$, we have
$g N / \ell \le R^2$ and $\ell^2 \le R^2 D \beta$: large $N$ falls into the
fixed-constant diffusion tag bound ([`Gas/Growing.lean`](../Gas/Growing.lean)),
while bounded $N \le M$ forces $\beta > j \ell^2$ from $h^2 g N = \ell^3$ and
is closed uniformly in $\ell$ by fixed-population cooling
([`Gas/ZeroTemp.lean`](../Gas/ZeroTemp.lean),
[`narrow_tags`](../Gas/Narrow.lean#L78)). Combining with $T = 0$ yields `K12`
and `K10` ([`Gas/K10.lean`](../Gas/K10.lean#L25)).

## 7. From fixed-tag uniformity to $P_2 \to 1/2$ and $\mathrm{PD}(1)$

For any central law on $S_N$ and any injection $e : \mathrm{Fin}\thinspace k \hookrightarrow \mathrm{Fin}\thinspace N$
($1 \le k \le N$), let $p_v$ and $q_v$ be the true and sampled fractions of
each cycle $v$ ($q_v = 0$ for unseen cycles). Because deletion preserves the
same-cycle relation ([`Gas/SampleCycles.lean`](../Gas/SampleCycles.lean)),
expanding the inner product gives the exact identity
([`variance_exact`](../Gas/ShareVariance.lean#L66))

$$
\mathbb{E} \sum_v (q_v - p_v)^2 = (1 - P_2)\left(\frac{1}{k} - \frac{1}{N}\right).
$$

For any $\delta \in (0, 1]$, letting $D$ be the empirical mass of sampled cycles
of length $\le \lfloor \delta k \rfloor$, rearrangement monotonicity gives
([`distance_bound`](../Gas/SampleDistance.lean#L41))

$$
\lVert q^\downarrow - p^\downarrow \rVert_1
  \le 2\left(D + \delta + \delta^{-2} \sum_v (q_v - p_v)^2\right).
$$

Since $E_k D = \lfloor \delta k \rfloor / k$ under $U_k$
([`Gas/SampleDust.lean`](../Gas/SampleDust.lean)), an induced-law TV error
$d_k$ yields $\mathbb{E} \lVert q^\downarrow - p^\downarrow \rVert_1 \le 2(2\delta + 2 d_k + 1/(\delta^2 k))$.
Choosing $\delta$ small, then $k$ large, and then advancing along $N \to \infty$
yields `K11_ranked` ([`Gas/K11.lean`](../Gas/K11.lean#L78)) and
`diffusion_cycles` ([`Gas/RegularCycles.lean`](../Gas/RegularCycles.lean#L16)),
while $k = 2$ gives `K11_pair` ([`Gas/SamplePair.lean`](../Gas/SamplePair.lean#L47))
and `K12_pair` ([`window_quarter`](../Gas/RegularCycles.lean#L37)) without
requiring $N \to \infty$.
