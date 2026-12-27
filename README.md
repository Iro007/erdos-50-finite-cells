# Two intervals for the totient distribution

**Ignacio Rosales · Partial result on [Erdős #50](https://www.erdosproblems.com/50)**

Schoenberg's distribution is

$$f(c)=\lim_{N\to\infty}\frac{1}{N}\#\{1\le n\le N:\varphi(n)<cn\},\qquad 0\le c\le1.$$

Erdős asked whether a finite positive derivative is impossible everywhere.
The open step here is to decide whether the two sequences below can
converge to the same positive number at even one interior point.

## Theorem

For each integer $Y\ge1$ choose $n$ uniformly modulo $Q_Y=\prod_{p\le Y}p$,
where the product runs over primes. Let $P_Y$ be the law of
$U_Y(n)=\prod_{p\le Y,\,p\mid n}(1-1/p)$. For every $0<x<1$ and $y\in\mathbb R$,

$$
f'(x)=y\quad\Longleftrightarrow\quad
Y P_Y([x-1/Y,x))\longrightarrow y\quad\text{and}\quad
Y P_Y([x,x+1/Y))\longrightarrow y.
$$

The derivative is relative to $[0,1]$. At zero every finite derivative
is nonpositive. At one there is no finite derivative. The Lean statements
quantify over every function satisfying the density definition.
Schoenberg's existence theorem supplies such a function separately.

- [Interior equivalence](Erdos50/Criterion.lean) and [endpoints and global reduction](Erdos50/Endpoints.lean).
- [Independent Lean check of the statement](experiments/IndependentCheck.lean) with the density definitions from Formal Conjectures and expanded periodic sums.
- [Research record](RESEARCH.md) with references, scope, failed approaches and exact finite experiments.

## Proof

**Finite averages.** For $Z\ge Y$, the Chinese remainder theorem
represents $U_Z$ as $U_Y V$ with $V$ independent of $U_Y$ and $0<V\le1$.
Uniformly in $Z$, the mean of $1-V$ is at most
$\sum_{p>Y}1/p^2=o(1/Y)$. To see the little-oh, split at $AY$ for any
fixed positive integer $A$. The first sum is at most $\pi(AY)/Y^2$
and the rest at most $1/(AY)$. Use Chebyshev's bound, then let $A$ grow.
[Patterns](Erdos50/Patterns.lean) · [Tail](Erdos50/Tail.lean)

For all real $a,b$, write $P_Y(a,b)=\Pr(a\le U_Y<b)$, with value zero
if $a\ge b$. For $0\le a\le b\le1$, $Z\ge1$ and $d>0$ we have

$$P_Z(a+d,b)-1/(Zd)\le f(b)-f(a)\le P_Z(a,b+d)+1/(Zd).$$

Indeed the average of $U_Z(n)-\varphi(n)/n$ over $1\le n\le N$ is
at most $\sum_{p>Z}1/p^2\le1/Z$ by counting multiples. Take $N$ to
infinity along multiples of $Q_Z$ and charge each error of size at
least $d$ to this average. [Density](Erdos50/Density.lean)

**Local comparison.** Write $r=1/Y$, fix $d>0$ and suppose
$\mathbb E(1-V)\le qd$ uniformly in $Z\ge Y$. By Markov's inequality
the event $1-V\le d$ has probability at least $1-q$ and is independent
of $U_Y$. On this event $0\le U_Y-U_Z=U_Y(1-V)\le d$. Hence

$$(1-q)P_Y(a,b)\le P_Z(a-d,b).$$

Suppose $P_Y(x-t,x+t)\le Ct$ for every $t\ge r$. If
$[a,b]\subseteq[x-R,x+R]$, $R\ge r$, then

$$P_Z(a,b)\le P_Y(a,b+d)+C(R+d)q.$$

For a fixed tail loss $w=1-V>d$, the event requires $U_Y$ in the
centered window of radius $R+w$. Its conditional mass is at most
$C(R+w)$ by independence. Integrating costs at most $C(R+d)q$.
For $0\le a\le b\le1$, combine the density inequalities with these
finite comparisons and send $Z$ to infinity at fixed $Y,d$. We obtain

$$(1-q)P_Y(a,b)\le f(b)-f(a-2d)\quad\text{if } a-2d\ge0,$$

$$f(b)-f(a)\le P_Y(a,b+2d)+C(R+d)q$$

where the second inequality uses the local bound, $R\ge r$,
$x-R\le a$ and $b+d\le x+R$.
[Transfer](Erdos50/Transfer.lean)

**Obtaining the local bound.** A finite derivative gives
$f(x+t)-f(x-t)=O(t)$ at small $t>0$. The lower comparison with $d=t$
and $q=1/2$ then gives the required bound for $P_Y$ whenever $t\ge r$
and $Y$ is large. For large $t$ use total mass one.

Conversely, convergence of the two sequences gives
$P_Y(x-r,x+r)\le Kr$ for every $Y\ge N$. Enlarge $N$ so that the
tail mean is at most $r/32$ there. Set $C=8K+4N$. Prove the local
bound by strong induction on $Y\ge N$. When $4t\ge1/N$ it is automatic.
Otherwise $Z=\lfloor1/(2t)\rfloor$ satisfies $N\le Z<Y$ and
$2t\le s=1/Z\le4t$. Apply the finite upper comparison from $Z$ to $Y$
with $R=s$, $d=s/2$ and $q=1/16$. Since $t+d\le s$, the enlarged
interval fits in the two cells at $Z$. The result is at most
$Ks+3Cs/32\le7Ct/8$.
The density comparison at fixed $t$ with $d=t$ and $Y\to\infty$ now
gives $f(x+t)-f(x-t)\le2Ct$ for small $t$.
[Control](Erdos50/Control.lean)

**Sampling.** Let $F(t)$ denote either $f(x)-f(x-t)$ or $f(x+t)-f(x)$,
and $A_Y$ the corresponding normalized cell. For each fixed
$0<\epsilon<1/4$ take $d=\epsilon r$, $q=\epsilon$ and $R=2r$.
We need $\mathbb E(1-V)\le\epsilon^2r$. For $Y\ge Y_0(x,\epsilon)$
the comparisons and both local bounds give, with $K'$ independent of
$\epsilon$ and $Y$,

$$
F((1-2\epsilon)r)\le(A_Y+K'\epsilon)r,\qquad
(A_Y-K'\epsilon)r\le F((1+2\epsilon)r).
$$

The extra mass at the shared endpoint is bounded using
$(1-\epsilon)P_Y(x,x+2d)\le f(x+2d)-f(x-2d)=O(d)$.
If $F(t)/t\to y$, first take $Y\to\infty$ and then $\epsilon\downarrow0$.
For the converse, use monotonicity of $F$ and take
$Y=\lceil(1+3\epsilon)/t\rceil$ for the lower estimate and
$Y=\lceil(1-3\epsilon)/t\rceil$ for the upper one. Let $t\downarrow0$
and then $\epsilon\downarrow0$. This proves the equivalence.
[Cells](Erdos50/Cells.lean) · [Sampling](Erdos50/Sampling.lean)

**Endpoints.** For $u=1/p$ the local factor in $\mathbb E U_Y^{-2}$ is
$1-u+u(1-u)^{-2}\le1+8u^2\le\exp(8u^2)$. Since $\sum_p 1/p^2\le1$,
we have $P_Y(0,2h)\le4e^8h^2$. In the density comparison take $d=h$
and let the cutoff tend to infinity to get the same bound on
$f(h)-f(0)$. At one, $f(1)=1$ and the empty pattern has weight
$\prod_{p\le Y}(1-1/p)\ge1/(2\sqrt{2Y+1})$ by comparison with 2
and all odd integers from 3 to $2Y+1$. For the latter, multiply
$((2k+2)/(2k+3))^2\ge(2k+1)/(2k+3)$ for $0\le k<Y$.
The finite lower comparison
on $[1,2)$ retains at least half this weight for large $Y$ in
$[1-r,2)$. Since $f(0)=0$, we have $f(1-2r)\le P_Z(0,1-r)+1/(Zr)$.
Take the complement and send $Z\to\infty$ at fixed $Y$ to get
$1-f(1-2r)\ge1/(4\sqrt{2Y+1})$. The left quotients are unbounded.
[Endpoints](Erdos50/Endpoints.lean)

## What a bound on families of prime patterns can detect

Fix $x>0$, $0<\varepsilon\le2$ and use the union of the two cells.
Allow the bits for primes in $S$ to vary, with a common assignment
outside $S$ and $\prod_{p\in S}p\le Y^{2-\varepsilon}$, where $S$
contains only primes at most $Y$. Uniform $o(1/Y)$ mass for the hits
of every such family is equivalent to $o(1/Y)$ for the largest
individual atom in the window. Both follow from a finite derivative
at an interior point. The equivalence explains the obstruction to
summing over arbitrarily many patterns.
[Formal statements](Erdos50/Packing.lean) · [Proof and references](RESEARCH.md#packing-and-the-limit-of-single-atom-tests)

## Reproduce

Use Elan with the pinned Lean and Mathlib v4.36.0, and Python 3.10 or newer.

~~~sh
lake exe cache get
lake build
lake env lean experiments/IndependentCheck.lean
lake env lean experiments/ShiftWindows.lean
python3 experiments/cells.py 20 37 2
python3 experiments/audit_sweep.py 20 60
~~~

The audit prints the axioms of the main results. The separate
[translated-window experiment](experiments/ShiftWindows.lean) checks
a counterexample to a proposed extension using only differentiability.
The expected axiom list is
$\,\mathrm{propext},\,\mathrm{Classical.choice},\,\mathrm{Quot.sound}$.
To replay each proof module separately, run

~~~sh
lake env python3 - <<'PY'
from pathlib import Path
from subprocess import check_call
for module in sorted(Path('Erdos50').glob('*.lean')):
    check_call(['leanchecker', '-v', 'Erdos50.' + module.stem])
PY
~~~

For cutoffs 20 through 60 the exact minimum of the ratio of the largest
to the smallest normalized cell mass, requiring all masses positive, is
$6652551471207438230/3529071806809851409\approx1.8850711562$.
The computations cover every real center in the open unit interval
for that finite block. Convergence to a common positive value requires
the ratio to tend to one on arbitrarily late blocks at the same fixed center.

## Credit and scope

Ignacio Rosales directed the project. Devin (Cognition) developed the
argument, wrote the formalization and ran the checks. A separate Devin
session reviewed the proofs and supplied the independent checks.
Earlier work established finite-prime tangent criteria using families
of rescaled intervals. This project gives a direct Lean proof using
two specified cells per integer. See the [comparison with earlier work](RESEARCH.md#formal-result-and-review).
The definitions copied into the audit are covered by the
[Formal Conjectures license](experiments/LICENSE-FormalConjectures).
