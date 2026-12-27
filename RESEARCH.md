# Erdős #50 — distribution of Euler's totient ratio

## Question (27 December 2026)

[Bloom's formulation](https://www.erdosproblems.com/50) reads

> Schoenberg proved that for every $c\in [0,1]$ the density of
> $\{ n\in \mathbb{N} : \phi(n)<cn\}$ exists. Let this density be denoted by
> $f(c)$. Is it true that there are no $x$ such that $f'(x)$ exists and is positive?

For $c\in[0,1]$ put

$$f(c)=\lim_{N\to\infty}\frac1N\#\{1\le n\le N:\varphi(n)<cn\}.$$

Does any $x\in[0,1]$ have a **finite strictly positive** derivative?
The derivative is relative to the closed interval, including its one-sided
endpoints. The conjectured answer is negative. The listed award is $250.
The existence of $f$ and the statement $f'=0$ almost everywhere are known.
The remaining question includes even a single exceptional point.

- [Catalogue](https://erdosproblemaday.com/problem/50), [Bloom](https://www.erdosproblems.com/50),
  [teorth database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml),
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/50.lean).
- P. Erdős, Some of my favourite problems in number theory, combinatorics,
  and geometry (1995), p. 171.
- [Tenenbaum and Toulmonde (2006)](https://doi.org/10.7169/facm/1229442631),
  pp. 321–323, and [Toulmonde (2006)](https://doi.org/10.1016/j.jnt.2005.10.015).
  The main term near a fixed value $\varphi(m)/m$ is a large spike.
- [Lean formalization by Sky](https://github.com/ChironTheCentaur/rh-lab-erdos50)
  of the classical singularity theorem and special cases.
- [July working report](https://erdosproblemaday.com/report/50) and
  [backlands420](https://erdosproblemaday.com/submission/nup4rk) construct
  exceptional sets with infinite upper Dini derivative.
- [Italiano](https://erdosproblemaday.com/submission/tagwck) and
  [Moreno Ruiz](https://erdosproblemaday.com/submission/daa4ll) use a
  lower bound for the logarithm of the selected prime product to estimate
  the mass of tubes around exceptional sets. A singleton is consistent
  with their Hausdorff gauge estimates.
- I checked [Bouchard's claim](https://doi.org/10.5281/zenodo.21778285),
  especially equations (39)–(42). Equal first-order increments of the
  limiting distribution do not require an individual term to produce
  both increments. For example, the empirical distributions of $k/(N+1)$,
  $1\le k\le N$, converge to the uniform law. Each term has the form
  $e^{-U}$ with $U>0$ and fails the proposed identity (29), while the
  limiting derivative is 1. The transfer in §6 needs an additional argument.

## Attempts and current target

Write $S=\sum_p B_p\log(p/(p-1))$ where the independent bits have
$\Pr(B_p=1)=1/p$. The totient distribution is the law of $e^{-S}$.
For a cutoff $Y$ and a squarefree product $d$ of primes at most $Y$, the
finite law has mass $\prod_{p\le Y}(1-1/p)/\varphi(d)$ at $\varphi(d)/d$.

1. A single spike excludes an approximant whose mass is comparable with
   the distance to the proposed tangent point on infinitely many scales.
   This ignores a possible contribution from many much smaller masses.
2. Removing a prime of size $P$ translates $S$ by about $1/P$. The
   spacing between successive integer shifts is of order $1/P^2$.
   For windows $h\ll 1/P^2$, a continuum approximation to that translation
   kernel loses control of the individual hits. Differentiability at the
   center only controls the aggregate mass on the larger scale.

## Formal result and review

Let $Q_Y=\prod_{p\le Y}p$ over primes and let $P_Y$ be the distribution
of $\prod_{p\le Y,\,p\mid n}(1-1/p)$ on $0\le n<Q_Y$. Define

$$L_Y(x)=Y P_Y([x-1/Y,x)),\qquad R_Y(x)=Y P_Y([x,x+1/Y)).$$

For any $f$ satisfying the defining density hypothesis, any $0<x<1$
and $y\in\mathbb R$, the derivative is $y$ if and only if both sequences
converge to $y$. The proof starts from the natural density, proves the
finite CRT identities and uses the uniform mean loss $o(1/Y)$ when
extending the cutoff. A bare Markov inequality would cost $o(1)$ in a
window of width $1/Y$. Conditioning on the omitted factors and estimating
the local mass of the prefix improves this to the needed scale.
In the reverse direction, an induction using an earlier cutoff $Z<Y$
with $2t\le1/Z\le4t$ gives linear growth in windows of radius $t\ge1/Y$.
The remaining squeeze uses monotonicity and integer cutoffs with
reciprocal asymptotic to a fixed multiple of the desired increment.

At zero, $f(h)-f(0)\le4e^8h^2$. At one, along $h=2/Y$, the left
quotient is eventually at least $Y/(8\sqrt{2Y+1})$. The empty selected
pattern contributes to $[1,2)$ for the finite product. The proof passes
to the complement before taking the limit. See [the interior statement](Erdos50/Criterion.lean)
and [the endpoint and global statements](Erdos50/Endpoints.lean).
Schoenberg's existence theorem is a separate classical result. The
formal reduction is stated for every $f$ satisfying the hypothesis.

An independent adversarial review recompiled all nine modules and checked
the density definition, both implications, and the one-sided endpoint
conventions. The [independent Lean audit](experiments/IndependentCheck.lean)
compares with the definitions in Formal Conjectures and expands both finite
sums. All audited theorems use only propext, Classical.choice and Quot.sound.
The nine modules also passed kernel replay individually with `leanchecker`.
No mathematical objection to the reduction remained after review.

Several independent notes already treat finite prime tangents. The
[inverse-scale note](https://github.com/1337isnot1337/solved-conjectures/blob/a809bf44204ecdcafbf39cf6c5ad6028a9250141/research/bounty-continuation-2026-11-21/erdos50/inverse-scale-cutoff.md)
gives necessity. The [11 December](https://github.com/eliottcassidy2000/math/blob/9ec5199468fe38e98656d4ea4ce3c021f61d22c7/05-knowledge/results/hadamard_erdos50_multiscale_converse_short_head_20261211.md),
[12 December](https://github.com/eliottcassidy2000/math/blob/3fbac8dfe841b49adaca7cf2f8b0f1ff2c73e865/05-knowledge/results/kaczynski_erdos50_nonmonotone_prefix_tangent_converse_20261212.md)
and [18 December](https://github.com/eliottcassidy2000/math/blob/36c81a0a60527ce227ab891aef4dac96cb17370d/research/fermat-erdos50-local-tangent-core-bootstrap-and-critical-atom-exclusion.md)
notes discuss converses for the full family of rescaled intervals.
The latest uses a related induction. This project's proposed contribution
is the two-interval formulation at consecutive integer cutoffs and its direct
Lean proof. Priority remains open to external review.

[Zhu's correction of 13 December](https://github.com/vzhu08/math-results/blob/main/results/totient-tangents/README.md)
credits the earlier equivalences at power cutoffs. In logarithmic
coordinates the note considers jumps $\log(p/(p-1))$ and tests all
compactly supported Lipschitz functions at scale $h$. For primes near $P$
the relevant intervals have length of order $hP^2$ in the prime variable.
The quoted short interval estimate requires $hP^2\gg P^{17/30+\delta}$
for a fixed $\delta>0$, explaining the threshold $P\ge h^{-\alpha}$
with $\alpha>30/43$. For integers $P\to\infty$ with $P=o(h^{-1/2})$,
the gap $\log(P^2/(P^2-1))\sim1/P^2$ between consecutive integer jumps
exceeds $h$. Iterating the same estimate with the final width fixed
therefore loses its hypothesis. The positive conditional bias in the product
of the remaining small primes established in the note lacks an opposing
upper bound here.

## Exact finite experiments

The statistic is the maximum of all the $L_Y,R_Y$ in a block divided by
the minimum, requiring every entry to be positive. For each atom $u$,
the right cell accepts centers in $(u-1/Y,u]$ and the left in $(u,u+1/Y]$.
The two Python implementations use integer coordinates, respectively
with a common multiple and a factorial. The first prunes on a fixed
tolerance and reports one minimizing piece if any survive. The independent
sweep visits every transition and joins adjacent minimizing pieces.

| Inclusive block | Minimum observed by exact sweep | One maximal minimizing interval |
|---|---|---|
| 20–36 | $1776584/1228315$ | $(109/396,19/69]$ |
| 20–37 | $2651219/1762365$ | $(337/1221,29/105]$ |
| 20–60 | $6652551471207438230/3529071806809851409$ | $(5505375193/19780175580,23224320/83441027]$ |

The $20$–$60$ sweep used 2,067,397 pieces. A tolerance of $3/2$ first
fails at $37$ when starting at $20$. Changing the start to $40$ allows
38,943 pieces through $60$. All these statements are finite computations.

## Testing the use of a derivative on translated windows

Fix a prime $p$. Undoing the factor $1-1/p$ at center $1/2$ takes a
window of radius $h$ to a window of radius $hp/(p-1)$ about
$c_p=p/(2(p-1))$. A tempting extension to small primes would use a
derivative at the original center to estimate the mass of these windows
from below. The following single counterexample rules out that inference
from monotonicity, continuity and differentiability alone.

Put $a_n=1/(n+1)$ for integers $n\ge0$ and

$$G(t)=\sup_n\max\{\min(0,t),\min(a_n,2t-a_n+a_n^2/8)\}.$$

Then $F(x)=(1+G(2\max(0,x)-1))/2$ is continuous, nondecreasing, zero to
the left of 0 and one to the right of 1. The branches are uniformly
2-Lipschitz and $|G(t)-t|\le t^2$. Thus $F(1/2)=1/2$ and $F'(1/2)=1$.
The gap $a_m-a_n\ge a_m^2/2$ for $m<n$ makes $G$ constant on each
$[a_n-a_n^2/16,a_n+a_n^2/16]$. For every prime $p$ we obtain

$$F(z)=c_p\qquad\text{whenever}\qquad |z-c_p|\le 1/(32(p-1)^2).$$

Consequently all these translated windows have zero mass when
$h\le 1/(32p(p-1))$. This holds simultaneously up to any cutoff $P$
if $h\le1/(32P(P-1))$. For $p=2$ the interval intersects the unit
interval in $[31/32,1]$. The [Lean experiment](experiments/ShiftWindows.lean)
proves the pointwise identities, including the constant extension and
quadratic remainder. Zero mass follows by continuity. An independent
review checked the construction and the dependence of the widths on $p$.
The example concerns general distributions. The specific arithmetic law
in #50 imposes extra constraints.

## Packing and the limit of single-atom tests

For $x>0$ consider the finite window $W_Y=[x-1/Y,x+1/Y)$.
For a residue $n$ let $e_p(n)=1_{p\mid n}$, and for an arbitrary real
vector $v$ put

$$D_v(n)=\sum_{p\le Y}(\log p)(e_p(n)-v_p)^2.$$

At fixed $0<\varepsilon\le 2$, the following three conditions are
equivalent, even without the derivative hypothesis.

1. The largest mass of a single value in $W_Y$ is $o(1/Y)$, counting
   all residues giving the same value. Take zero for an empty window.
2. Uniformly in $v$, residues hitting $W_Y$ with
   $2D_v(n)\le(1-\varepsilon/2)\log Y$ have probability $o(1/Y)$.
3. Uniformly over sets of free primes $S\subseteq\{p\le Y\}$ with
   $\prod_{p\in S}p\le Y^{2-\varepsilon}$ and a common prescription
   of the remaining bits, the hits satisfying the prescription have
   probability $o(1/Y)$.

Here probability is cardinality divided by $Q_Y$. In each uniform
statement, given a positive tolerance, the threshold on $Y$ precedes
the choice of the family. A finite derivative in the interior implies
all three statements. See [Packing](Erdos50/Packing.lean), especially
the results masks_iff_atoms and scores_iff_atoms.

**Proof.** At an interior point of finite derivative, take $d=c/Y$
with $0<c\le1/4$. For a hit $u$, the local comparison gives
$P_Y(\{u\})/2\le f(u+d)-f(u-2d)$ for all sufficiently large $Y$.
For fixed $c$ the right side is $3cy/Y+o(1/Y)$ uniformly over the
window by the derivative at $x$. Let $c$ decrease to zero.

For two distinct values $u>w$ in the window, cancel their common
prime factors in the two Euler products. The resulting identity is
$uA=wB$ for positive integers $A,B$, each at most the product of the
primes on which the bits differ. Thus $(u-w)A=w(B-A)\ge w>x/2$ for
large $Y$, and the log weight of the differing bits is at least
$g=\log(xY/4)$. For a family of $N$ residues in the window, let $b$
be the largest multiplicity of a value there. Summing over ordered
pairs and expanding squares about the common template gives

$$N(N-b)g\le \sum_{n,m}D_{e(m)}(n)\le 2N\sum_n D_v(n).$$

Under condition 2's score restriction, the last term is at most
$(1-\varepsilon/4)gN^2$ for large $Y$. Hence $N\le4b/\varepsilon$,
giving 1 to 2. Choosing $v_p=1/2$ on the free primes gives
$4D_v(n)=\sum_{p\in S}\log p$ on the prescribed family, giving 2 to 3.
For 3 to 1, the empty set of free primes suffices. Equal values have
identical bits because the largest differing prime would divide just
one of the two cancelled cross products. Thus all residues at a single
value fit the same prescription.

The [11 December disagreement test](https://github.com/eliottcassidy2000/math/blob/247679343bbd6d48081829a9beef1d8960d0e308/05-knowledge/results/erdos50_multihead_cancelled_height_and_disagreement_erdos_20261211.md#L38-L51)
uses binary centers. Real centers allow several values, and the
[Plotkin bound](https://doi.org/10.1109/TIT.1960.1057584) controls their
number. The independent reviewer pointed out that a single-atom
obstruction can be recovered in the reverse direction as well.
The Lean equivalences incorporate this limitation. A growing union of
such families could still contribute on the scale $1/Y$.

## Open step

Erdős #50 is still open. It remains to exclude a common strictly positive
limit at any one center. A fixed bad block allows convergence after that
block. The individual-atom obstruction of 18 December also admits every
rational center that is not a finite Euler product. The packing
equivalences leave exactly that obstruction in place. The next test is
to bound the conditional contribution of patterns whose largest selected
prime is below $Y^\alpha$ for $\alpha<1/2$. The example above shows why
one needs a count of actual totient products hitting the translated
windows, or a different argument using the joint prime law.
