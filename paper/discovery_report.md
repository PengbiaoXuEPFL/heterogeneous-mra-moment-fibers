# Full-spectrum rational families with equal moments in heterogeneous dihedral MRA

**Candidate first main theorem (one-dimensional ambiguity at generic points).** For three conformations under $D_5$ with unknown positive weights, the 19 linearly independent invariant moment coordinates through order four have **generic rank exactly 16** on the 17-dimensional parameter space. The generic fourth-order fiber is therefore locally one-dimensional even when all three conformations are strictly positive and have full spectra, pairwise distinct means, and pairwise distinct reflection-even parts. The generic rank at order five is 17, and on a dense open set the mixture can be uniquely recovered up to independent dihedral actions on the conformations and permutation of their labels. Section 10 gives the structural upper bound, two rational determinants, and exact ranks for ten cases.

**Generic and exceptional points.** In the same $L=8,K=3$ model, a generic point with unknown weights is already locally identifiable through order four. The positive rational equal-weight pair in Section 5 has identical moments through order six. Section 11 extends the even-length result to real algebraic parameters for every $K$ and proves that rational pairs of inequivalent mixtures with matching moments exist in the same half-turn swap submodel if and only if $K=2,3$. At odd lengths the phases separate earlier under an explicit condition on the spectra of the axes, although odd-length mixtures of full-spectrum signals can still agree through order four. Section 12 studies two pMRA folds introduced in 2026 and gives witnesses for which projection preserves the first distinguishing order.

Consider full signals, the uniform dihedral action, and strictly positive conformations and probabilities. At every length $L\ge5$, just two equal-weight conformations give a rationally parameterized curve **along which the first three moment tensors are constant**. With three equal-weight conformations, **the first five tensors can all be held constant**. For both families one can compute explicitly the first higher-order invariants that detect the angle. In one even-length construction the half-turn shift adds a conjugation ambiguity. A separate submodel with variable weights has exact worst-case order $4K-2$ for every $K$.

## 1. Model and a worked example <a name="L9"></a>

Index the coordinates by $j\in\mathbb Z/L$ and set $(Sx)_j=x_{j-1}$, $(Rx)_j=x_{-j}$, and $D_L=\{S^rR^\epsilon:0\le r<L,\ \epsilon=0,1\}$. Let $e_j$ be the $j$-th unit vector. Given $K$ signals and a positive probability vector $w$, define

$$
M^{(d)}(X,w)=\frac1{2L}\sum_{k=1}^K w_k\sum_{g\in D_L}(g x_k)^{\otimes d}.
$$

<a name="L17"></a>Equivalence means that there are a permutation $\pi$ and independently chosen group elements $g_k$ for the conformations such that $x_k=g_k y_{\pi(k)}$ and $w_k=w'_{\pi(k)}$. To rule out equivalence we use a weaker distance that ignores the weights,

$$
d_D(x,y)=\min_{g\in D_L}\|x-gy\|_2,\quad
D(X,Y)=\min_\pi\sqrt{K^{-1}\sum_k d_D(x_k,y_{\pi(k)})^2}.
$$

We use Euclidean distance in the original coordinates without dividing by $\sqrt L$. A signal has full spectrum if its unnormalized DFT $\widehat x_f=\sum_j x_j e^{-2\pi i f j/L}$ is nonzero at every frequency. Under this convention the second-order frequency information is the average power spectrum, and order three retains only frequency triples with zero sum. Reflection averages a complex value with its conjugate and thus retains the **real part** of the weighted bispectrum.

**Smallest example.** Take $L=5$. On either side each conformation has probability $1/2$.

| | Conformation 1 | Conformation 2 |
|---|---|---|
| $X$ | $(6,3,2,2,1)$ | $(6,2,3,1,2)$ |
| $Y$ | $(6,14/5,13/5,7/5,6/5)$ | $(6,7/5,14/5,6/5,13/5)$ |

The first three tensors agree entry by entry. The optimal matching distance is $2/\sqrt5$, and each conformation satisfies $|\widehat x_f|\ge4$ at every frequency. The scalar $\mathbb E\sum_i(x_i-2)^4$ is larger for $X$ than for $Y$ by $576/625$. The formulas below extend this same example to every $L\ge5$.

## 2. Why the moments agree and the dimension of the fiber

**Lemma (common reflection-even part).** Suppose $Ra=a,\ Rb_k=-b_k$ and let the conformations be $a+b_k$. Let row $k$ of $B$ be $b_k^T$ and put $W=\operatorname{diag}(w)$. Fixing $a$ and $B^TWB$ fixes all moments of orders one through three. If $H^TWH=W$, replacing $B$ by $HB$ allows both mixtures to use the same known weights.

**Proof.** Pair $S^r$ with $S^rR$. For any test vector $v$, write $A=\langle v,S^ra\rangle$ and $U_k=\langle v,S^rb_k\rangle$. Averaging the pair replaces $(A+U_k)^d$ by $[(A+U_k)^d+(A-U_k)^d]/2$. For $d=1,2,3$ this gives $A, A^2+U_k^2, A^3+3AU_k^2$, respectively. After weighting, the only quantity involving the odd parts is $\sum_k w_k U_k^2$, which the matrix above determines. Evaluation on all $v$ determines the symmetric tensor because in characteristic zero each monomial coefficient is a positive integer multiple of the corresponding tensor entry. Averaging over all $r$ completes the proof.

Equal weights allow the entire group $O(K)$. For example, when $L\ge 2K+1$ take $a=2\mathbf{1}+4e_0$ and $b_j=e_j-e_{-j}$ for $1\le j\le K$. For $Q\in O(K)$ each signal has a unique peak of $6$ at $0$, and its remaining coordinates lie in $[1,3]$. Only the identity and $R$ preserve the peak location, so two orthogonal matrices give equivalent mixtures precisely when their rows differ by a signed permutation. After taking the finite quotient, a single moment fiber still contains a set of dimension $K(K-1)/2$. This gives a lower bound on its dimension. Rational rotations in $O(K)$ also give rational signals.

Even for two prescribed, unequal rational probabilities one can take $\rho=w_2/w_1$ and

$$
H(t)=\frac{1}{1+\rho t^2}
\begin{pmatrix}1-\rho t^2&-2\rho t\\2t&1-\rho t^2\end{pmatrix},\qquad t\in\mathbb Q.
$$

Direct multiplication gives $H^TWH=W$. At a sufficiently small nonzero angle the two new rows give conformation orbits different from the original ones. Once a rational point has been fixed, overall scaling can increase the distance. The equal-weight examples in the next section already have uniform separation at the original scale.

## 3. The sharp order on the two-conformation circle

Let $L\ge5$ and set

$$
a=2\mathbf{1}+4e_0,\quad b=e_1-e_{-1},\quad c=e_2-e_{-2}.
$$

Define $U(u,v)=ub+vc$. Take $X(0)=(a+b,a+c)$ and

$$
X(t)=(a+U(p,q),\ a+U(-q,p)),\qquad
p=\frac{1-t^2}{1+t^2},\quad q=\frac{2t}{1+t^2}.
$$

Both mixtures have weights $(1/2,1/2)$. Since $p^2+q^2=1$, the lemma gives identical first, second, and third moments for every $t$. The DFT of an odd signal is purely imaginary. The DFT of the common even part equals $4$ at each nonzero frequency and $2L+4$ at zero frequency. All signals are strictly positive with full spectrum. The unique peak and nonzero odd part give each signal a trivial stabilizer.

**Distance and the continuous parameter.** When the peaks are misaligned, one peak coordinate alone differs by at least $3$. Once the peaks are aligned, it suffices to compare the two coordinate axes with the two rotated lines. The vectors $b,c$ are orthogonal and both have squared norm $2$, so
$$D(X(0),X(t))^2=4(1-\max(|p|,|q|)).$$
For $t\in[1/5,1/3]\cap\mathbb Q$ the distance from the same base point satisfies $D\ge2/\sqrt{13}>0.1$. These values of $t$ give pairwise inequivalent mixtures because their phases $\theta=\arg(p+iq)$ differ by a nonzero amount smaller than $\pi/2$. The entire interval is separated from the base point by a uniform positive distance, although rational parameters within the interval can be arbitrarily close.

**The ambiguity occurs at the mixture level.** For $L\ge7$, the lag-two autocorrelation $\sum_i x_i x_{i+2}$ of a single conformation $a+ub+vc$ equals the corresponding autocorrelation of the common even part minus $u^2$. For $0<q<p<1$, every single conformation in $X(t)$ therefore differs even at order two from every single conformation in $X(0)$. These differences cancel exactly in the mixture.

Write $z=x-2\mathbf{1}$ and $H_m=\mathbb E\sum_i z_i^m$, taking the expectation over the mixture. Since $H_4=4^4+2(p^4+q^4)$, the fourth-order moment at each nonzero parameter above differs from that at the base point. For $L\ge7$ also take

$$
F_m=\mathbb E\sum_i z_i^{m-2}(z_{i-2}z_{i+1}+z_{i+2}z_{i-1}).
$$

Both are dihedral invariants. Centering introduces only known lower-order moments. For $m=4$,
$$
H_4=4^4+\tfrac32+\tfrac12\cos4\theta,\qquad F_4=-\tfrac14\sin4\theta.
$$
Thus order four recovers the mixture equivalence class **on the entire circle**, with the angle taken modulo $\pi/2$. Fourth order also suffices for $L=5$. Section 5 gives the precise exception at $L=6$.

## 4. Three conformations can agree through order five

Take $\omega=(-1+i\sqrt3)/2$ and use the rational basis $(1,\omega)$ to label points of the odd plane by $x+y\omega\mapsto U(x,y)$. Set
$$
\zeta=\frac{1+t\omega}{1+t\omega^2}=x+y\omega,\quad
x=\frac{1-t^2}{1-t+t^2},\quad y=\frac{2t-t^2}{1-t+t^2}.
$$
Then $x^2-xy+y^2=1$. The three equal-weight conformations are $a+U(u,v)$, with successive coefficient rows
$$
(x,y),\quad (-y,x-y),\quad (y-x,-x).
$$
These correspond to $\zeta,\omega\zeta,\omega^2\zeta$. Reflection adds their three negatives, giving precisely the sixth roots of unity multiplied by $\zeta$. For a monomial $z^j\bar z^k$ of degree less than $6$, root averaging retains only the terms with $j=k$, for which $|\zeta|^{2j}=1$. Every tensor coordinate is a linear combination of these monomials, and the final average over translations preserves equality. Thus orders one through five are **simultaneously** fixed. The same proof explains why the two-conformation case gives a square.

Each coefficient has absolute value at most $2/\sqrt3$. All conformations are therefore strictly positive in every coordinate, have a unique peak, and have magnitude at least $4$ at every frequency. For example, take $t=0$ and $t=1/3$. The latter has rows $(8,5)/7,(-5,3)/7,(-3,-8)/7$. The minimum squared distance between individual orbits is $10/49$, the squared optimal root-mean-square (RMS) matching distance is $8/21$, and the squared optimal bottleneck distance is $26/49$. For $t\in[1/4,1/3]\cap\mathbb Q$ the mixtures remain uniformly separated from the base point. Indeed, $y\in[7/13,5/7]$ and $x-y\in[3/7,8/13]$, so every row has at least one coordinate at distance $2/7$ or more from the nearest integer, whereas every base-point coefficient is an integer. The mixtures throughout the interval are pairwise inequivalent.

Let $\theta=\arg\zeta$. Then
$$
H_6=4^6+\frac{80}{27}-\frac8{27}\cos6\theta.
$$
At the two sample points, $H_6(1/3)-H_6(0)=57600/117649$. For $L\ge7$,
$$
F_6=-\frac{512}{3}-\frac{20}{27}+\frac2{27}\cos6\theta
        +\frac2{9\sqrt3}\sin6\theta .
$$
These two sixth-order scalars recover $\theta\pmod{\pi/3}$, exactly the angular equivalence relation for the unordered hexagon. The formulas apply to every $L\ge7$. For a single row $z=4e_0+ub+vc$, direct enumeration of the support gives $F_m(z)=-2u^{m-1}v-2\cdot 4^{m-2}uv$ for $m=4,6$. Only $i=0$ and $i=\pm1$ contribute. Substitution of the coefficient rows into this expression and into $H_m$ gives the rational identities above.

## 5. Why an even length can conceal the phase for one additional order

First fix $b,c$ as in Section 3 and take $m=2K$ with $K\in\{2,3\}$. The table gives the smallest order through which moments must be measured to distinguish **every pair of inequivalent mixtures on this parameter circle**. Individual pairs may separate sooner.

| Length | Two-conformation circle | Three-conformation circle |
|---|---:|---:|
| $5$ | 4 | 6 |
| $6$ | **5** | **7** |
| Every $L\ge7$ | 4 | 6 |

For small lengths, take $J_d=\mathbb E\sum_i z_i^{d-2}(z_{i+1}z_{i+2}+z_{i-1}z_{i-2})$. Write $C=\cos(m\theta)$, with $S=\sin(m\theta)$ for two conformations and $S=\sin(m\theta)/\sqrt3$ for three. Direct expansion gives $J_d=A_0+A_C C+A_S S$ as tabulated below. Every entry in the last column is nonzero, so these values together with $H_m$ recover the angle.

| $L$ | $K$ | $d$ | $A_0$ | $A_C$ | $A_S$ |
|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 4 | $-1/4$ | $1/4$ | $-1/4$ |
| 5 | 3 | 6 | $4612/27$ | $-4/27$ | $4/9$ |
| 6 | 2 | 5 | $-3$ | $-1$ | $-1$ |
| 6 | 3 | 7 | $18352/27$ | $8/27$ | $8/9$ |

**Extension to arbitrary even lengths.** Let $L=2h\ge6$, keep $b=e_1-e_{-1}$, and replace the second direction with $c=e_{h-1}-e_{-(h-1)}$. The case $h=3$ gives precisely the exception in the preceding table. We now have $S^h b=-c,\ S^h c=-b$. For two and three conformations, swapping the coefficients $u,v$ takes $\zeta$ to $i\bar\zeta,\omega\bar\zeta$, respectively. The additional root of unity and the overall minus sign merely permute the vertices of the polygon after reflection.

In the expansion at order $m$, all terms with fewer than $m$ odd factors are already independent of phase. Only the degree-$m$ term involving the odd part alone remains. The half-turn maps the odd parts of one conjugate polygon to those of the other, so the two terms agree after averaging over the full group. Thus **moments are constant on the entire circle through order $m-1$, and conjugate angles agree even at order $m$**. The scalar $H_m$ still determines $\cos(m\theta)$.

To distinguish conjugate angles, set $A=4$ and take
$$
V=\tfrac12\mathbb E\sum_i z_i
\big(z_{i+1}^{m-1}z_{i+h-1}+z_{i-1}^{m-1}z_{i-h+1}\big),\qquad
D_m=\mathbb E(u^{m-1}v-v^{m-1}u).
$$
Averaging over the polygon's coefficient rows gives $D_4=\operatorname{Im}(\zeta^4)/4$ and $D_6=-2\operatorname{Im}(\zeta^6)/(9\sqrt3)$. Subtracting the value of $V$ at the conjugate angle obtained by swapping the coefficients from its value at the original angle gives $A D_m$ for $h\ge4$ or $2A D_m$ for $h=3$. For a single row, $V$ equals $Au^{m-1}v$ for $h\ge4$ and $2Au^{m-1}v-A^{m-1}u^2$ for $h=3$. Pairing $i$ with $-i$ in the sum cancels all terms without the anchor because their total degree is odd. If the anchor occurs in an adjacent factor, the other side must have a nonzero coordinate at $\pm(h-2)$, which happens precisely when $h=3$. Thus **$m+1$ is the sharp recovery order on the entire modified parameter circle**. This statement depends on the chosen odd directions. At the same even length another circle, such as those used in Sections 3 and 4, can already be recovered at order $m$.

Take $t=1/3$ and its complex conjugate. At all even $L\ge6$ the two-conformation example has $D=2/5$, agrees through order four, and differs at order five. The three-conformation example has $D^2=32/147$, agrees through order six, and differs at order seven. The minimum squared distances between individual orbits on opposite sides are $4/25$ and $8/49$, respectively. These distances follow by fixing the peak and checking the finite set of matchings of two or three rows. Moving the peak costs more. The support of the nonzero odd coordinates contains the index $1$ and generates the entire cyclic group.

## 6. The exact threshold for variable weights

**Theorem (reflection-odd line).** Fix a reflection-even vector $a$ and a nonzero reflection-odd vector $b$. Restrict the conformations to the known set $a+rb$ with $r>0$. If each side has at most $K$ conformations with unknown positive weights, the tensors through order $4K-2$ determine the radii and weights after merging identical radii. The bound is sharp. At each $L\ge3$ it is attained by strictly positive integer signals with positive rational probabilities and cross-orbit separation $\sqrt2$.

**Lower-bound construction.** Choose any $0<r_1<\cdots<r_{2K}$ and write
$$
s_i=r_i^2,\qquad \lambda_i=\frac{1}{\prod_{j\ne i}(s_i-s_j)},\qquad
C=\sum_{\lambda_i>0}\lambda_i .
$$
The signs alternate, and each sign group has $K$ terms. Use weights $\lambda_i/C$ in the positive group and $-\lambda_i/C$ in the negative group. Interpolate $z^j$ at the nodes $s_i$ by the Lagrange formula and compare coefficients of $z^{2K-1}$. This gives $\sum_i\lambda_i s_i^j=0$ for $0\le j\le2K-2$ and $\sum_i\lambda_i s_i^{2K-1}=1$. In particular, the weights on either side sum to $1$. Each reflection pair retains only even powers of the radius, so the tensors agree through order $4K-3$. The difference at order $4K-2$ is $C^{-1}|D_L|^{-1}\sum_g(gb)^{\otimes(4K-2)}$, whose coordinate-diagonal contraction is strictly positive.

**Upper bound.** Since $\langle a,b\rangle=0$, a contraction of the order-$2j$ tensor gives $\mathbb E\|a+rb\|^{2j}=\mathbb E(\|a\|^2+s\|b\|^2)^j$. Triangular back-substitution recovers the first $2K-1$ moments of $s$. The difference of two measures with at most $K$ atoms each has support of size at most $2K$. The Vandermonde matrix for the known moments has full column rank, so the difference measure vanishes. This gives the sharp threshold on the known line.

**Explicit integer examples.** Take $r_i=i$, $b=e_1-e_{-1}$, and $a=(2K+1)\mathbf{1}+(4K+4)e_0$. At every nonzero frequency the real part of each DFT equals $4K+4$. Misaligned peaks give differences of at least $4K+4-2K$ at both distinct peak locations. With peaks aligned the distance is $\sqrt2|r-s|$ or $\sqrt2(r+s)$. Thus $d_D(a+rb,a+sb)=\sqrt2|r-s|$, and both the minimum cross-distance and the optimal RMS distance between the two mixtures equal $\sqrt2$.

| $K$ | Positive group $(r,w)$ | Negative group $(r,w)$ | First difference in the expected sum of coordinate powers |
|---:|---|---|---|
| 2 | $(2,7/8),(4,1/8)$ | $(1,7/16),(3,9/16)$ | Sixth power, difference $315$ |
| 3 | $(2,165/256),(4,11/32),(6,3/256)$ | $(1,33/128),(3,165/256),(5,25/256)$ | Tenth power, difference $155925$ |

## 7. Numerical search and rational reconstruction

The search used SciPy L-BFGS-B. For each $(L,K)$ we ran three rounds with seeds 17, 43, and 89, allowing at most 200 steps per trial before refining the residual. The first round fixed a randomly generated left-hand mixture and fitted the right-hand mixture. The second varied the signals and positive weights on both sides. The third used a manually chosen common even part and two-dimensional odd part, with the coefficient arrangement from Section 3 and random initial $(p,q)$. The optimization did not impose the circle equation. At $L=4$ the odd subspace is one-dimensional, so this round used $c=2b$. For $K=3$ the third round provisionally added a common third conformation. The hexagon certificate with three genuinely distinct orbits came from the subsequent symbolic generalization. The floating-point vectors from the unconstrained search were not themselves identified as members of the rational family.

The loss was $\sum_{d=1}^3\|\Delta M^{(d)}\|_F^2+8\max(0,0.30-D)^2+10^{-9}\sum_{x,f}|\widehat x_f|^{-2}$, with the spectral penalty applied to both sides. The implementation imposed a numerical floor of $10^{-30}$ on spectral energy. In the unconstrained search a softmax parameterized the weights. Each orbit under the group action and coordinate permutations was represented by one moment coordinate, weighted by its multiplicity among ordered entries to preserve the Frobenius norm of the original tensor. The regularizers located separated full-spectrum candidates, after which minimum-norm Newton steps refined the moment equations. The acceptance criteria were
$$
R=\sqrt{\sum_{d=1}^3\|\Delta M^{(d)}\|_F^2}<10^{-14},\quad D>0.1,\quad \min_{x,f}|\widehat x_f|>10^{-8}.
$$
The final numerical check independently enumerated every ordered tensor entry. It converted the stored binary floating-point signals and weights to exact integer ratios and computed each difference numerator before returning to floating point to evaluate the norm. Numerical softmax weights and exact rational probability certificates were treated separately.

| $L$ | $K=2$ hits in rounds 1/2/3 (3 trials per round) | $K=3$ hits in rounds 1/2/3 (3 trials per round) |
|---:|:---:|:---:|
| 4 | 3 / 2 / 3 | 3 / 3 / 3 |
| 5 | 2 / 3 / 2 | 3 / 3 / 3 |
| 6 | 1 / 3 / 2 | 3 / 3 / 3 |
| 7 | 3 / 2 / 2 | 2 / 3 / 3 |
| 8 | 1 / 3 / 3 | 3 / 3 / 3 |

A total of $24+28+27=79$ trials passed, covering all ten cells. Only diagnostics were retained for failed trials. Repeating all 90 trials in the same environment produced byte-identical JSON. For the nine structured two-conformation hits at $L=5,6,7,8$, we reconstructed $p,q$ from the coordinates and computed the SVD of the six columns $(p^2,pq,q^2,p,q,1)$. The two smallest singular values were $1.47\times10^{-16}$ and $0.589$, respectively. After normalization, rational reconstruction with denominators at most 24 recovered the unique numerical relation with coefficients $(1,0,1,0,0,-1)$. We then used $t=q/(1+p)$ to choose nearby parameters with small denominators. The table uses the admissible signed row permutations to put the angle in the sector $p\ge|q|$.

| $L$ | Seed | Fitted residual $R$ | Fitted $t$ | Nearby exact $t$ | Exact $(p,q)$ |
|---:|---:|---:|---:|---|---|
| 5 | 89 | $5.68\,10^{-16}$ | 0.3032563 | $7/23$ | $(240,161)/289$ |
| 6 | 43 | $4.92\,10^{-16}$ | −0.1996914 | $-1/5$ | $(12,-5)/13$ |
| 7 | 89 | $1.33\,10^{-16}$ | −0.3743175 | $-3/8$ | $(55,-48)/73$ |
| 8 | 89 | $5.13\,10^{-17}$ | 0.1146023 | $2/17$ | $(285,68)/293$ |

An independent algebraic reconstruction treated each coordinate of $\Delta M$ as a polynomial of total degree at most 3 in $\mathbb Q[p,q]$. We first computed the integer group averages at ten interpolation nodes for the monomial basis, then solved the interpolation equations over the rationals with SymPy and computed the Gröbner basis for all coordinates. At every $L=5,\ldots,15$ the ideal was **exactly** $\langle p^2+q^2-1\rangle$. The rational line $q=t(1+p)$ through $(-1,0)$ gives the formulas in Section 3, and substitution gives an identically zero remainder. Since each tensor is translation invariant and symmetric, fixing the first index to zero and sorting the remaining indices covers every coordinate. An independent check verified full spectrum for each rational sample by computing $\gcd(\sum_j x_j z^j,z^L-1)=1$. The floating-point hits approximate this curve. The rational points subsequently chosen for the table lie in the exact solution set, and integer arithmetic confirms that their tensor differences vanish.

## 8. Dimension, prior work, and scope

After identifying translations, reflections, and index permutations, orders one through three have a total of
$$
N(L)=3+2\lfloor L/2\rfloor+\operatorname{round}(L^2/12)
$$
orbit coordinates. Order one gives one coordinate. Distances index the second-order coordinates and the third-order coordinates with repeated indices. Three distinct indices define positive cyclic gaps, and rotations and reflections realize all permutations of those gaps. The last term thus counts unordered partitions of $L$ into three positive integers. With unknown weights there are $KL+K-1$ parameters. For example, for $L=60,K=2$ there are $363$ moment coordinates and $121$ model parameters, yet the fixed moments in Section 3 still admit an entire rational curve. The count $N(L)$ is a count of linear coordinates. Algebraic dependencies between them remain.

- **Genericity of individuals and mixtures.** Every explicit example has the stipulated full spectrum. The common reflection-even part, prescribed odd directions, or restriction to radii on a single line imposes algebraic constraints across conformations. The resulting special fibers are therefore compatible with identifiability of generic mixtures on an open set. For a fixed orthogonal matrix other than a permutation matrix, each of the maps $(a,b_1,\ldots,b_K)\mapsto a+b_i$ and $\mapsto a+\sum_j Q_{ij}b_j$ is surjective onto the entire signal space. Thus all individual conformations can simultaneously lie in any prescribed dense Zariski open set. In a neighborhood of a strictly separated example one can also preserve positivity and the distance bound and choose rational parameters.
- **Nonvanishing bispectra.** To make the reflection-averaged bispectrum strictly positive at every admissible frequency triple, replace the anchor $4e_0$ with $8e_0$ in the two- and three-conformation examples. The time-domain one-norm of the odd part is at most $4$, so the ratio of the imaginary to the real part of each Fourier coefficient has absolute value at most $1/2$. Writing the three ratios as $u,v,w$, the real part of the triple product divided by the product of the three real parts is $1-uv-uw-vw\ge1/4$. The proof of matching low-order moments still applies. The numerical tables and scalar formulas use the original anchor $4e_0$.
- **Direct dihedral precedents.** Theorem 2.6 of Edidin and Katz addresses generic single-signal orbits. Their Example 4.5 already gives two full-spectrum single-signal orbits with matching first three moments at $L=5$. Third-order ambiguity despite full spectrum therefore has an explicit precedent. Below we independently calculate the two third-order candidate orbits of a generic real signal for $L=5$, and in Section 10 we select a branch using fourth-order mixture observations. Boumal and coauthors study low-order numerical demixing in heterogeneous cyclic MRA. Weicht and Wein list the heterogeneous extension as a direction for future work on dihedral and projected MRA. [Edidin and Katz, Example 4.5](https://arxiv.org/pdf/2408.09599#page=15) · [Boumal et al.](https://arxiv.org/abs/1710.02590) · [Weicht and Wein, Section 9](https://arxiv.org/html/2606.11701v1#S9)
- **Established mathematical mechanisms.** The low-order moment properties of regular polygons are classical spherical designs on the circle. Moment matching for finitely supported measures and Vandermonde weights are also classical. Wu and Yang explicitly obtain matching through order $4K-3$ for Gaussian scale mixtures. Here the questions are how these mechanisms produce quantitatively separated orbits under an **unprojected dihedral action with fixed weights and full support**, and how the half-turn shift conceals the first pair of phase harmonics for one further order. The search for this report did not identify the same explicit rational families and sharp length-by-length classification. Establishing priority and assessing publication prospects still require peer review and more systematic citation tracking. [Hong, spherical designs on the circle](https://doi.org/10.1016/S0195-6698(82)80036-X) · [Wu and Yang, Section 7.3](https://arxiv.org/pdf/1807.07237#page=31)
- **Order and physical interpretation.** Recovery on the entire circle and recovery of at most $K$ atoms on a known line are statements about their respective parameter spaces. The optimal uniform worst-case order for the full model remains open. Section 10 gives a sufficient order for generic mixtures. The model uses a uniform angular distribution, real signals, and the complete discrete dihedral action. Three-dimensional cryo-EM projections, nonuniform orientations, and experimental noise require their own models.

## 9. Reproduction and starting points for formalization

The original search used Python 3.12.8, NumPy 2.4.2, SciPy 1.17.0, and SymPy 1.14.0. Run the commands below from the repository root. The first repeats the historical search and updates the archived JSON. The remaining commands check the results over the rationals or integers.

```sh
python3 -B archive/search_ghosts.py --workers 4
python3 -B archive/rationalize.py
python3 -B scripts/verify_polygons.py
python3 -B scripts/verify_even.py
python3 -B scripts/verify_weighted.py
```

[search_ghosts.py](../archive/search_ghosts.py) and [numerical_hits.json](../archive/numerical_hits.json) give the search procedure, trial-by-trial screening, and coordinates of accepted hits. [rationalize.py](../archive/rationalize.py) reads the hits and extracts the rational curve from the full system of moment equations. For $L=5,\ldots,15$, [verify_polygons.py](../scripts/verify_polygons.py) checks the low-order polynomials for two and three conformations, the exact higher-order scalars, and the actual tensors at $t=0,1/3$. [verify_even.py](../scripts/verify_even.py) checks the conjugation exception at even lengths. [verify_weighted.py](../scripts/verify_weighted.py) checks the sharp unequal-weight threshold and both sets of integer examples.

The original report proposed starting the Lean 4 formalization with either the common-even-part lemma or the rational point in Section 1. Tensor equality can be expressed as equality of finite group sums for each tuple of indices, then established by reflection pairing, binomial expansion, and a quadratic-form identity. The stronger even-length result also requires a support identity for $S^{L/2}$. For all lengths, a full-spectrum certificate can use a separate lemma that the odd part has purely imaginary DFT and the anchor has positive real Fourier coefficients. Specific rational points also admit polynomial Bézout certificates. At this stage the report already included Python checks and mathematical proofs. The Lean declarations now available and their scope are listed in the [reproduction guide](../README.md).

## 10. Generic local identifiability orders and the fourth-order defect for $D_5$ <a name="L225"></a>

<a name="L227"></a>**Theorem 1.** The parameters are $K$ ordered real signals and $K-1$ free probabilities, so the dimension is $n=KL+K-1$. For the standard uniform $D_5$ action with $K=3$, the moment map $M_{\le4}$ has generic rank $16$, and $M_{\le5}$ has generic rank $17$. Here generic points lie in the intersection of a nonempty Zariski open subset of real parameter space with the positive-probability domain. One may simultaneously require strictly positive, full-spectrum signals with trivial stabilizers and distinct DC values across conformations. The constant rank theorem gives real dimension one for the fourth-order fiber locally at such regular points. Quotienting by the finite group and by label permutations preserves this dimension.

<a name="L229"></a>**The missing rank at order four.** Take the single-conformation invariants
$$
s=\sum_i x_i,\qquad P=\sum_i x_i^2,\qquad Q=\sum_i x_i x_{i+1}.
$$
Write $v=(1,s,s^2,P,Q)^T$. Its mixture Gram matrix $G=\mathbb E[vv^T]$ can be read from the moments through order four. Each conformation contributes a rank-one matrix, so $\operatorname{rank}G\le3$. Partition the matrix in $3+2$ blocks as $\left(\begin{smallmatrix}H&B\\B^T&C\end{smallmatrix}\right)$. When the three $s_k$ are distinct, $\det H=(\prod_k w_k)\prod_{i<j}(s_i-s_j)^2>0$, and hence
$$
C=B^T H^{-1}B .
$$

Write $m_j=\mathbb E s^j$ with $m_0=1$, and set $p_j=\mathbb E[s^jP]$ and $q_j=\mathbb E[s^jQ]$. Border $H$ by a column on the right and a row below to obtain the following three $4\times4$ minor identities. The middle identity uses $P$ for the added row and $Q$ for the added column.

$$
\boxed{\det\begin{pmatrix}
1&m_1&m_2&p_0\\
m_1&m_2&m_3&p_1\\
m_2&m_3&m_4&p_2\\
p_0&p_1&p_2&\mathbb E[P^2]
\end{pmatrix}=0}
$$

$$
\boxed{\det\begin{pmatrix}
1&m_1&m_2&q_0\\
m_1&m_2&m_3&q_1\\
m_2&m_3&m_4&q_2\\
p_0&p_1&p_2&\mathbb E[PQ]
\end{pmatrix}=0}
$$

$$
\boxed{\det\begin{pmatrix}
1&m_1&m_2&q_0\\
m_1&m_2&m_3&q_1\\
m_2&m_3&m_4&q_2\\
q_0&q_1&q_2&\mathbb E[Q^2]
\end{pmatrix}=0}
$$

<a name="L267"></a>Each of the three submatrices factors through three columns, so its determinant vanishes even when $H$ is singular. For $U,V\in\{P,Q\}$ write $b_U=(\mathbb E U,\mathbb E[sU],\mathbb E[s^2U])^T$. Expansion of the bordered determinant gives $(\det H)\mathbb E[UV]-b_U^T\operatorname{adj}(H)b_V$. On $\det H\ne0$ one can solve for the three lower-right moments.

This gives three independent constraints on $\mathbb E P^2,\mathbb E PQ,\mathbb E Q^2$. Explicitly, the Jacobian minor of $s^2,P,Q$ with respect to the first three coordinates at $x=e_0$ is $4$, so the three invariants are algebraically independent. Their six quadratic monomials extend to a basis of the full space of linear fourth-order invariants. Among these monomials, $s^4,s^2P,s^2Q$ together with the lower-order moments already give $H,B$. Thus three of the 19 moment coordinates are rational functions of the remaining 16. All order-$17$ Jacobian minors vanish on a dense open set and hence vanish everywhere as polynomials. This upper bound applies to the full model, including conformations with different even parts and different DC values. Moreover, on $\det H\ne0$ these three Schur complement relations define precisely the Zariski closure, within this open set, of the fourth-order moment image. Removing the three solved coordinates leaves 16 affine coordinates. The graph of the relations on this open set is irreducible of dimension 16. The nonzero minor below proves that the moment image also has dimension 16 and hence is dense in the graph. This describes the algebraic closure of the image. The actual image with positive weights also satisfies inequalities. The Gram rank constraint for finitely supported measures is classical in the moment problem. [Curto, Fialkow, and Möller](https://arxiv.org/abs/math/0610882)

<a name="L271"></a>**An integer-verifiable lower bound.** Sort the ordered index tuple $I$ and let $F_I$ be the sum of all **distinct monomials** in its dihedral orbit. The quantity $\mathbb EF_I$ and the corresponding tensor entry differ by a nonzero orbit-size factor. Order the basis by degree and then by lexicographic orbit representative. Order the columns by conformation and coordinate, followed by $w_1,\ldots,w_{K-1}$. Take
$$
(4,5,1,6,5),\quad(1,3,7,1,2),\quad(5,1,1,6,6),\qquad w=(1,2,3)/6.
$$
Use zero-based indices. At order four the first 16 rows and columns give rational Jacobian determinant $44492344000000/27$. At order five, rows $0,\ldots,15,19$ and all 17 columns give determinant $965403222426500000/729$. Both minors use the same signals. For arbitrary fixed known positive weights, keep only the first 15 signal columns. The integerized minor of their first 15 rows is $8242581150720000000$. Changing the weights only rescales columns by nonzero factors. Thus the fixed-weight $(5,3)$ model, including equal weights, is generically locally identifiable at order four. The weights must vary along the one-dimensional fiber of the 17-parameter model. The three signal sums are $21,14,19$, and every single-signal polynomial is coprime to $z^5-1$. The script also checks that the odd parts remain distinct under all independent group alignments.

| $L$ | $K$ | Parameter count | Generic rank (cumulative through $d=1,2,3,\ldots$, up to the first full rank) | Minimum local identifiability order $d_{\rm gen}$ | First full-rank integer minor modulo 101 |
|---:|---:|---:|---|---:|---:|
| 5 | 2 | 11 | 1, 4, 9, 11 | 4 | 77 |
| 5 | 3 | 17 | 1, 4, 9, **16**, 17 | **5** | 17 |
| 6 | 2 | 13 | 1, 5, 12, 13 | 4 | 31 |
| 6 | 3 | 20 | 1, 5, 12, 20 | 4 | 68 |
| 7 | 2 | 15 | 1, 5, 13, 15 | 4 | 73 |
| 7 | 3 | 23 | 1, 5, 13, 23 | 4 | 32 |
| 8 | 2 | 17 | 1, 6, 16, 17 | 4 | 54 |
| 8 | 3 | 26 | 1, 6, 16, 26 | 4 | 70 |
| 10 | 2 | 21 | 1, 7, **21** | 3 | 17 |
| 24 | 3 | 74 | 1, 14, **74** | 3 | 81 |

For the first eight cases the third-order coordinate counts by length are $9,12,13,16$, all smaller than the corresponding numbers of unknown parameters. The last two cases are additional checks at the first length for each of the two $K$ values where the third-order coordinate count permits full column rank. At these lengths the nonzero minors establish generic **local** identifiability at order three. Every rank in the table has both lower and upper bounds. Exact minors give the lower bounds. Matrix dimensions or the Schur complement above give the upper bounds. The script divides the signal derivative columns by their positive weights to obtain integer entries, selects rows and columns modulo 101, performs exact integer elimination and determinant evaluation with SymPy, and restores the probability factors. All points, chosen rows and columns, and unreduced determinants are in [generic_jacobian_certificates.json](../data/generic_jacobian_certificates.json). Run [check_generic_jacobian.py](../scripts/check_generic_jacobian.py) to reconstruct the certificates from scratch.

<a name="L292"></a>**Fourth-order rank comparisons at the same rational point.** Fix the three signals above and the unknown-weight model, and vary only the observations. The table gives cumulative Jacobian ranks over $\mathbb Q$. The $C_5$ action preserves the orientation of shifts, while $D_5$ also averages reflections. Section 12 defines the two outputs of odd-length pMRA.

| Observation for $L=5,K=3$ | Coordinates through order four | $d\le1$ | $d\le2$ | $d\le3$ | $d\le4$ |
|---|---:|---:|---:|---:|---:|
| $C_5$ shifts | 25 | 1 | 4 | 11 | **17** |
| $D_5$ shifts and reflections | 19 | 1 | 4 | 9 | **16** |
| Odd-length pMRA fold | 14 | 1 | 4 | 8 | **13** |

The first 17 rows for $C_5$ give the full-column-rank orbit-sum Jacobian minor $365319941734104780997/26244$. The two first-order pMRA means are identically equal, so the cumulative rank through order four is at most 13. Section 12 gives a minor attaining this bound. Together with the Schur upper bound for $D_5$, this proves that all three fourth-order ranks are generic in their respective models. [Exact rank and minor checks](../scripts/audit_rank_controls.py)

**Demixing by DC.** Assume the $s_i$ are distinct. From $\mathbb E s^j$ for $0\le j\le 2K-1$, solve for the monic annihilating polynomial using a size-$K$ Hankel matrix, then recover the DC labels and their probabilities using the roots and the associated Vandermonde system. For any single-signal invariant $F$ of degree at most 3, the mixture moments also give $\mathbb E[s^j F]$ for $0\le j<K$. The same Vandermonde system recovers each $w_iF(x_i)$. This requires moments only through order $d=\max(2K-1,K+2)$. At lengths for which the first three single-conformation moments uniquely determine a generic orbit, this yields generic global recovery of mixtures of up to $K$ conformations. We complete the final step separately for real signals under $D_5$. [Edidin and Katz, the single-signal problem](https://arxiv.org/pdf/2408.09599)

<a name="L304"></a>**Two candidate single-conformation orbits for $D_5$.** Use the unnormalized DFT and write $z_1=\widehat x_1,z_2=\widehat x_2$. Apart from the DC value and the two powers, the first three moments give only $\Re U,\Re V$, where
$$
U=z_1^2\overline{z_2},\qquad V=z_1 z_2^2 .
$$
Indeed, the only zero-sum frequency triples without zero frequency, up to simultaneous negation, are $(1,1,-2)$ and $(1,2,2)$. The two powers determine $|U|,|V|$. When $z_1z_2\ne0$ and $\Im U\Im V\ne0$, each has two conjugate choices. The integer matrix of the phase map $(\arg z_1,\arg z_2)\mapsto(\arg U,\arg V)$ is $\left(\begin{smallmatrix}2&-1\\1&2\end{smallmatrix}\right)$ with determinant 5. The map is surjective on the two-dimensional phase torus, and its five-element kernel is generated by cyclic shifts. Reflection conjugates $U,V$ simultaneously, so the four sign choices give **exactly two** $D_5$ orbits, represented by $(U,V)$ and $(U,\overline V)$.

<a name="L310"></a>**One fourth-order mixture scalar excludes the other seven branches.** The single-conformation quantity $T=\Re(z_1^3z_2)$ is invariant under shifts and reflections, so $\overline T=\sum_i w_i T(x_i)$ is a linear contraction of the measured fourth-order mixture tensor. By the identity $UV=|z_2|^2 z_1^3z_2$, conjugating only $V_i$ in conformation $i$ changes $\overline T$ by
$$
\delta_i=\frac{2w_i\,\Im U_i\,\Im V_i}{|z_{2,i}|^2}.
$$
Relative to the true mixture, the three distinct DC labels give $2^3$ candidates. Flipping branches on a nonempty subset $S$ adds $\sum_{i\in S}\delta_i$ to the scalar. To exclude the seven competing mixtures it therefore suffices that the following seven quantities be nonzero:
$$
\delta_1,\quad \delta_2,\quad \delta_3,\quad
\delta_1+\delta_2,\quad\delta_1+\delta_3,\quad\delta_2+\delta_3,\quad
\delta_1+\delta_2+\delta_3\quad\text{are all nonzero}.
$$
<a name="L320"></a>Clearing the nonzero power denominators gives polynomial nonvanishing conditions in the real parameters. For a simultaneous witness, take $a=(24+7i)/25,b=(12+5i)/13$. Give all three labels positive-frequency coordinates $(z_1,z_2)=(a^2 b,\bar a b^2)$, DC values $10,11,12$, respectively, and weights $(1,2,4)/7$. Then both quantities in $U=a^5,V=b^5$ have nonzero imaginary parts, and each $\delta_i$ equals the same nonzero constant times $w_i$. Both branches have strictly positive time-domain signals because the two Fourier magnitudes are 1 and DC exceeds 4. Hence the seven conditions hold simultaneously on a dense Zariski open set, where only the true mixture agrees with the observed $\overline T$. [Exact check of both branches and all seven conditions](../scripts/audit_d5_branches.py)

<a name="L322"></a>Thus at order five, three conformations under $D_5$ can first be demixed by DC and then resolved using the available fourth-order scalar. Together with the one-dimensional generic fiber at order four, this puts the minimum generic global recovery order at exactly 5. For two conformations under $D_5$ the same argument only requires that $\delta_1,\delta_2,\delta_1+\delta_2$ all be nonzero, so order four suffices. For $6\le L\le8$, single-conformation separation applies after demixing the two conformations. At each of these four lengths the third-order coordinate count is smaller than the two-conformation parameter count, so the minimum generic global order is 4 throughout $5\le L\le8$. The remaining conclusions obtained solely from nonzero minors give local identifiability.

## 11. The half-turn theorem for arbitrary $K$, rational obstructions, and odd lengths

<a name="L326"></a>**Theorem 2 (real algebraic families and their rationality classification).** For every $K\ge2$ and every even $L=2h\ge6$, the four-coordinate odd support of Section 5 admits pairs of equal-weight mixtures of strictly positive, full-spectrum conformations with real algebraic coordinates whose tensors agree through order $2K$ and differ at order $2K+1$. The submodel uses the same $a=2\mathbf{1}+4e_0$ and $b=e_1-e_{-1},\ c=e_{h-1}-e_{-(h-1)}$. Among all collections of $K$ rows paired by the coefficient swap $(u,v)\mapsto(v,u)$, **an inequivalent rational swap pair with matching moments through order $2K$ exists if and only if $K=2,3$**. This rational obstruction applies to arbitrary collections of $K$ rows, without assuming they lie on a circle, and persists as $L$ increases. For $K\ge4$, rational constructions in the full model outside this pairing and support remain open.

**Construction.** The half-turn $T=S^h$ and $R$ generate a Klein four-group. On the odd plane, $R$ acts as $-I$ and $T$ sends $(u,v)$ to $(-v,-u)$. In the coordinates $s=u+v,\ d=u-v$ one has $T(s,d)=(-s,d)$, and the swap is complex conjugation in the coordinate $s+id$. Take
$$
s_j+id_j=\exp\big(i(\theta+j\pi/K)\big),\quad
u_j=(s_j+d_j)/2,\quad v_j=(s_j-d_j)/2,\quad 0\le j<K.
$$
The signals are $a+u_j b+v_j c$. Completing the set by reflection gives a regular $m=2K$-gon, so every coefficient tensor of order less than $m$ is independent of angle. At order $m$ only the pure odd part can differ. The half-turn $T$ interchanges the pure odd parts of the conjugate polygons, so they still agree after full group averaging. The difference between the conjugate mixtures in the order-$m$ **unshifted coefficient moment** $\mathbb E[s^{m-1}d]$ is $2^{2-m}\sin(m\theta)$. By the anchor lemma below it can be read from the order-$m+1$ signal tensor. Taking $\theta=\pi/(4K)$ gives a nonzero real algebraic example. The optimal orbit matching distance between the two sides is $2\sin(\pi/(4K))$. After aligning the peaks, the two point sets on the unit circle are offset by half a step. Scaling both mixtures by $K$ makes the distance at least 1. The coordinates were already strictly positive and the real parts of the DFT were at least 4 before scaling. Phases with real algebraic coordinates on the unit circle, excluding $\sin(m\theta)=0$, yield infinitely many pairs. Each phase gives **one pair** matching through order $m$. The moments shared by the entire curve are those through order $m-1$.

**Anchor readout lemma.** Subtract the constant background and write the signal as $Ae_0+ub+vc$ with $A=4$. Suppose the two mixtures agree on all lower even-degree coefficient moments. For $i+j=2r\ge2$, use the order-$2r+1$ entry with $0$ appearing once, $1$ appearing $i$ times, and $h+1$ appearing $j$ times. Reflection cancels terms with an odd number of odd factors. Terms with exactly one anchor contribute $2A(-1)^j\mathbb E[u^i v^j]$ to the unnormalized group sum. If the anchor occurs at a nonzero probe of multiplicity one, the other distinct probe is at distance $h$ from it, where the odd part vanishes. If there is only one nonzero probe, its multiplicity is even. Terms containing at least three anchors are determined by lower coefficient moments. Induction therefore recovers all even-degree coefficient moments through degree $2r$ from the observed $M_{\le2r+1}$. In a comparison of the scalars, subtracting the known constant background contributes only lower-order terms. This also proves that the difference at order $m+1$ is observable.

**Proof of rational rigidity.** We now exclude nonpolygonal alternatives. Suppose a set of $K$ rows and its conjugate agree through signal order $2K$. The anchor lemma gives equality of coefficient moments through order $2K-2$ after adjoining the negatives of all rows. Set $A_i=s_i^2,B_i=d_i^2,C_i=s_i d_i$, where $A_i$ denotes a squared coordinate. The monomials that change sign under conjugation give exactly
$$
\sum_i C_i A_i^j B_i^k=0,\qquad j+k\le K-2 .
$$

1. Merge equal points $(A_i,B_i)$. If the support has fewer than $K$ points, a product of at most $K-2$ linear factors isolates any one point, so the combined weight at each point is zero. At fixed squared coordinates, the nonzero $C_i$ differ only in sign. Positive and negative signs occur equally often, and the original set is already equivalent to its conjugate. If there are $K$ distinct noncollinear points, then for any target point one can choose a line through two other points that avoids the target, and a further line avoiding the target through each remaining point. Degree-$K-2$ interpolation again isolates the target. An inequivalent solution must therefore have $K$ collinear points in squared coordinates, each with $C_i\ne0$. On a line the relevant Vandermonde kernel is one-dimensional and every coordinate of a kernel generator is nonzero.
2. If one squared coordinate is constant, use an overall sign for each row to choose the corresponding coordinate positive. The odd power sums of the other coordinate vanish through degree $2K-3$. Newton's identities show that its multiset is invariant under negation. If the line passes through the origin, write $B=\lambda A$ with $\lambda>0$. The power sums of $A$ of orders $1,\ldots,K-1$ agree for the two sign groups. Pad each group with zeros to $K-1$ entries and apply Newton's identities to obtain the same multiset. Neither case gives an inequivalent solution.
3. Write any remaining line as $\alpha s^2+\beta d^2=1$. In the hyperbolic case, interchange the axes if necessary and rescale them over the reals. Set $z=S+D$, so $(S+D)(S-D)=1$. After adjoining negatives, each row can be represented by $y_i=z_i^2>0$, and conjugation acts by reciprocation. The first $K-1$ power sums of the two sets $y_i$ and $1/y_i$ agree. Let $e_j$ denote the elementary symmetric functions of the former set. Newton's identities give $e_j=e_{K-j}/e_K$. Since $e_1,e_{K-1}>0$, it follows that $e_K=1$ and the two root multisets coincide.
4. In the elliptic case, rescaling the two axes over the reals gives $|z_i|=1$, with conjugation sending $y_i=z_i^2$ to $\bar y_i$. The same argument shows that $e_1,\ldots,e_{K-1}$ are all real and $e_{K-j}=e_K\bar e_j$. If $e_K$ is real, the root multiset is stable under conjugation. Otherwise every intermediate coefficient is zero, so the $y_i$ form a rotated regular $K$-gon. The original rows completed by their negatives are the image of a regular $2K$-gon under an invertible real linear map.
5. If all original rows are rational, the rotation by one vertex step sends two independent rational vertices to rational vertices in the original coordinates. Hence its matrix belongs to $\mathrm{GL}_2(\mathbb Q)$. Its eigenvalues are primitive roots of unity of order $2K$, so $\varphi(2K)\le2$ is necessary. Among $K\ge2$ this gives precisely $K=2,3$. Section 5 supplies explicit rational examples in both cases. The argument places no restriction on other mechanisms in the full space.

Tight designs on ellipses, rational affine images of regular polygons, and rigidity for ideal Prouhet–Tarry–Escott solutions on the unit circle have precedents. Here equality of the **original spatial tensors** gives interpolation constraints that force arbitrary coefficient rows onto a conic and show how spatial averaging conceals the difference for one further order. We do not claim priority for the regular-polygon classification itself. [Matsumura and Sawa, Section 4](https://arxiv.org/html/2502.17106v1#S4) · [Misawa, Sawa, and Špiranec, Theorem 2.18](https://arxiv.org/html/2611.25516v1#S2.SS4) · [Huck, rational affine images of regular polygons](https://arxiv.org/abs/0801.3218)

[verify_general_halfturn.py](../scripts/verify_general_halfturn.py) checks the construction exactly in $\mathbb Q[Z]/(\Phi_{8K})$ for $K=2,\ldots,10$ and checks each anchor readout coefficient for every even $L=6,\ldots,18$. The proof above covers the infinite range.

**The minimum field is attained.** The preceding necessary condition has a converse. For an inequivalent pair in the four-coordinate swap submodel that matches through order $2K$, suppose all coordinates of every conformation lie in a real field $F$. Then $F$ contains $F_K=\mathbb Q(\cos(\pi/K))$ because the trace of the one-step rotation is $2\cos(\pi/K)$. Conversely, let $\nu=\pi/K$, $c_0=\cos\nu$, and $q=1-c_0^2$. In complex coordinates $s+i\sqrt q\,d$ the matrix for one step of the rotation is
$$
U=\begin{pmatrix}c_0&-q\\1&c_0\end{pmatrix}.
$$
Start with $s_0=(1-qt^2)/(1+qt^2),\ d_0=2t/(1+qt^2)$, take successive $U^j(s_0,d_0)^T$, and return to signal coordinates by $u=(s+d)/2,v=(s-d)/2$. All coefficients lie in $F_K$, and $t$ may be rational. Choose $1/12\le t\le1/8$. The phase $\theta=2\arctan(t\sin\nu)$ then satisfies $0<2\theta<\nu/2$, so the angular difference between the conjugate and base points cannot be removed by a label permutation. For uniform bounds on coordinates and distances, choose the common even part $(2K+2)\mathbf{1}+(4K+4)e_0$ and scale all signals by $K$. Since $|d_j|\le1/\sin\nu\le K/2$, all coordinates are positive and the peak is unique. With peaks aligned the distance between the physical odd parts is at least $K$ times the Euclidean distance on the unit circle. The matching separation is therefore at least $2K\sin\theta\ge128/195$. Misaligning the peaks costs more. Thus $F_K$ is both necessary and sufficient. For $K=4$ the minimum field is precisely $\mathbb Q(\sqrt2)$. The script also checks the construction for each $K$ at $t=1/10$ in the minimum field.

**Separation of single conformations.** In the four-coordinate model, the third-order entries of the anchor lemma already give $u^2,uv,v^2$ for a single row, determining each conformation up to reflection. One may additionally require that all individual conformations lie in the dense open set of the single-signal separation theorem. Allow $a$ to vary over the entire reflection-even space and $b$ over the entire reflection-odd space, and set $c=-Tb$. The half-turn moment-matching argument still applies. At the phases chosen above, $u_j\pm v_j$ are nonzero and every single-conformation map $(a,b)\mapsto a+(u_j I-v_j T)b$ is surjective. The intersection of the preimages of finitely many dense open sets is still dense. The nonzero witness at order $2K+1$, positivity, and the strict distance bound persist in a real neighborhood of the original example. Within that neighborhood one can therefore choose each conformation generic while the mixture still fails to be identifiable. In the rational-coefficient examples for $K=2,3$, one can simultaneously choose rational $a,b$. The **rational impossibility** just proved applies only to the specified fixed four-coordinate swap submodel.

<a name="L360"></a>**Separation theorem for odd lengths.** Consider the equal-weight regular $m=2K$-gon coefficient model. Suppose $L\ge5$ is odd and that at every nonzero frequency at least one of the two independent real odd axes $b,c$ has a nonzero DFT coefficient. Then $M^{(m)}$ separates all phases on the known parameter circle up to $\theta\bmod 2\pi/m$. All lower orders are constant on the circle. The axes of an ellipse may first be changed by an invertible real transformation, which preserves joint support. The odd-length examples of Sections 3 and 4 satisfy this condition because $e_1-e_{-1}$ has nonzero DFT at every nonzero frequency for odd length.

For the proof let $h=b-ic$ and $W=|D_L|^{-1}\sum_g(gh)^{\otimes m}$. After averaging over roots of unity the only phase-dependent term at order $m$ is a nonzero constant times $\Re(e^{im\theta} W)$. It suffices to show that $\Re W,\Im W$ are linearly independent over the reals. Otherwise $W$ is a real tensor up to a complex phase. It is invariant under simultaneous reflection of all indices, so after removing this phase its multidimensional DFT also has real coordinates. Write $z_f=\widehat h_f$. Then $z_{-f}=-z_f$, and on zero-sum frequency tuples $\widehat W$ is precisely the product of the corresponding $z_f$. It vanishes on the other tuples. At least one zero-sum product is nonzero. Comparing two tuples padded with the same collection of opposite-frequency pairs shows that each $(z_f/z_1)^2$ is real. Use a color $e(f)\in\mathbb F_2$ to record whether the underlying ratio is real or purely imaginary, with $e(-f)=e(f)$. Pad a zero-sum quadruple $(f,g,-s,-t)$ to $m$ entries and compare it with a tuple of opposite pairs. This gives
$$f+g=s+t\quad\Longrightarrow\quad e(f)+e(g)=e(s)+e(t)\pmod 2$$
for four nonzero frequencies. In particular, $e(i+1)-e(i)$ is constant for $1\le i\le L-2$. Since $e(L-1)=e(1)$ and $L-2$ is odd, the increment must vanish. Hence all $z_f$ lie on the same line through the origin in the complex plane. The axes $b,c$ are real and odd, with purely imaginary individual DFTs, so this would make the axes linearly dependent over the reals, a contradiction. This gives a testable condition on the joint spectra of the axes.

<a name="L366"></a>**Full-spectrum counterexample at odd lengths.** Requiring only that each physical signal has full spectrum does not give a global odd–even distinction. Let $L$ be any odd multiple of 15. Use the period-three pattern $(0,1,-1)$ for $b$ and the period-five pattern $(0,1,0,0,-1)$ for $c$, and take $a=2\mathbf{1}+4e_0$. Let $p=4/5,q=3/5$ and take the two conformation coefficient rows $(p,q),(-q,p)$. On the other side negate the second coordinate in each row. The two conformations on either side each have probability $1/2$. All signals are positive and satisfy $|\widehat x_f|\ge4$. As in the square model, coefficient moments below order four agree. The fourth-order pure-odd difference contains only terms that are cubic in one axis and linear in the other. Under a uniform shift the shifts modulo 3 and 5 are independent, and the axis appearing linearly has zero mean. Thus **all fourth-order entries also agree**. After subtracting $2\mathbf{1}$ from the signals, the following fifth-order entry has exact difference
$$
\Delta M^{(5)}_{0,0,0,1,2}=-\frac4L\,pq(p^2-q^2)=-\frac{336}{625L}.
$$
<a name="L370"></a>This follows by placing the single anchor in turn at each of the two indices of multiplicity one. The remaining terms cancel. With aligned peaks, $\|b\|^2=10(L/15),\ \|c\|^2=6(L/15),\ \langle b,c\rangle=0$ and the minimum cross-distance is at least $4/5$. With misaligned peaks the peak coordinate differs by at least $13/5$. At $L=15$ the matching distance of the entire mixture is exactly $4/5$. Each axis of the odd plane misses frequencies, whereas every anchored physical signal has full spectrum. [verify_odd_parity.py](../scripts/verify_odd_parity.py) enumerates all entries of orders one through four for $L=15$ and checks the fifth-order difference, orbit distances, and polynomial coprimality certificates for the DFT at $L=15,45,75$.

## 12. Heterogeneous pMRA under two folding projections introduced in 2026

<a name="L374"></a>**Theorem 3 (transfer and first separation).** Let $J$ be a dihedral reflection with $\Pi J=\Pi$. Choose $k$ according to the mixture weights and observe the projection after a uniform shift, $Y=\Pi S^\ell x_k$. Then
$$
\mathbb E[Y^{\otimes d}]=\Pi^{\otimes d} M_D^{(d)}(X,w).
$$
This follows from $D_L=C_L\sqcup JC_L$. The projected sums over the two cosets agree term by term. Thus lower-order equalities for any heterogeneous pair transfer to its projection. To preserve the first higher order at which the original moments differ, one must show that the difference tensor lies outside the kernel of $\Pi^{\otimes d}$. We give a certificate for each of two operators.

**Even-length folding.** For $L=2h$, Weicht and Wein take $Y_j=x_{j-\ell}+x_{-1-j-\ell}$ for $0\le j<h$. For a single conformation the identity above is their Lemma 3.4. Linearity suffices to extend it to unknown heterogeneous weights. Every shift of the alternating vector is annihilated. In the anchored examples of Section 11, both mixtures have Nyquist coefficient equal to the actual anchor amplitude $A$ (4 in the unscaled base example). Subtracting the common $(A/L)((-1)^j)_j$ leaves every observation unchanged. The nonzero difference below proves that the first separation survives passage to the quotient by this invisible direction. [Weicht and Wein, equation (16) and Lemma 3.4](https://arxiv.org/html/2606.11701v1#S3)

More generally, in the four-coordinate swap model let $m$ be the degree of the first nonzero antisymmetric even-degree coefficient moment and write
$$
P(s,t)=\mathbb E[(su+tv)^m-(sv+tu)^m].
$$
Choose the observation direction $W_\lambda=Y_0+\lambda Y_{h-2}$. The difference of its moments of order $m+1$ between the two mixtures is $A(m+1)Q_h(\lambda)/h$, where
$$
Q_h(\lambda)=
\begin{cases}
P(\lambda-1,-\lambda),&h=3,\\
P(1,\lambda)+\lambda(\lambda-1)^m P(0,1),&h=4,\\
P(1,\lambda)+\lambda P(0,1),&h\ge5 .
\end{cases}
$$
Take $c=\Pi^T(e_0+\lambda e_{h-2})$ and let $B_s=c_{s+1}-c_{s-1}$. Under uniform shifts the two odd-part coefficients are $B_s,-B_{s+h}$. Reflection pairing cancels terms with an odd number of odd factors, and terms with three or more anchors are determined by the lower coefficient moments that already agree. The remaining contraction is $A(m+1)L^{-1}\sum_s c_s P(B_s,-B_{s+h})$. Collecting terms at the at most four nonzero locations of $c_s$ gives the three formulas above. For $h=3$ a nonzero homogeneous $P$ cannot vanish on the entire line $s+t=-1$. For $h\ge4$, if $Q_h$ vanished identically, substitution of $\lambda=0$ and antisymmetry would give $P(0,1)=0$ and hence make $P(1,\lambda)$ vanish identically, a contradiction. Testing the integers $0,\ldots,m+1$ in order will produce a witness. Thus **for every $K$, the real algebraic half-turn pairs still first differ at precisely order $2K+1$ after projection**.

For both rational examples in Section 5, $\lambda=3$ suffices. The following table gives $h$ times the projected moment difference, subtracting the swapped-angle value from the original-angle value. All lower-order differences vanish.

| $K$ | First differing order | $L=6$ | Even $L\ge8$ |
|---:|---:|---:|---:|
| 2 | 5 | $8064/25$ | $-32256/125$ |
| 3 | 7 | $-16473600/16807$ | $-16473600/2401$ |

The first difference on the unequal-weight odd line of Section 6 also survives. The two nonzero coordinates of $b=e_1-e_{-1}$ have the same parity after every shift, whereas the fold pairs indices of opposite parity. Thus $\Pi S^\ell b$ always has a $+1$ and a $-1$ at distinct output coordinates. The difference in the sum of coordinate powers at order $4K-2$ remains $2/C$.

<a name="L406"></a>**Odd-length folding.** In the model of Balanov, Katz, Bendory, and Edidin, $L=2h+1$ and $Y_j=x_{j-\ell}+x_{-j-\ell}$ for $j=1,\ldots,h$. The fixed coordinate 0 is omitted from this fold. Here $J=R$, so the same transfer lemma applies. For every rational CRT pair of Section 11 at odd lengths satisfying $15\mid L$, the first four projected moments agree, while
$$
\Delta\mathbb E[(Y_1+Y_2)^5]=\frac{960}{L}pq(p^2-q^2)=\frac{16128}{125L}.
$$
This observation direction sees the anchor only at shifts $\pm1,\pm2$. The two odd axes then give the paired values $\pm(2,1)$ and $\pm(-2,0)$. Substitution into the quartic coefficient difference gives the formula. Hence the observed distributions are distinct even after allowing equivalence along invisible directions. The generic single-signal separation studied in the odd-length paper is compatible with this heterogeneous counterexample. [Balanov et al., equation (2.2) and Theorem 3.1](https://arxiv.org/html/2605.25533v1#S2.SS1)

<a name="L412"></a>**Folded rank on the five-point grid.** For comparison at the same positive rational point in the 17-parameter model of Section 10, let $Y_1=x_{1-\ell}+x_{-1-\ell}$ and $Y_2=x_{2-\ell}+x_{-2-\ell}$. Conditional on a conformation, both means over uniform shifts equal $2s/5$, so $\mathbb E Y_1=\mathbb E Y_2$ also holds for every mixture. Thus the 14 projected coordinates of orders one through four provide at most 13 independent differentials.

| Through order four, $L=5,K=3$ | Coordinates | Generic rank | Local fiber dimension at a generic point |
|---|---:|---:|---:|
| $C_5$ shifts | 25 | 17 | 0 |
| $D_5$ shifts and reflections | 19 | 16 | 1 |
| Odd-length pMRA fold | 14 | 13 | 4 |

Order the projected moments by degree $d$ and then by the exponent $j=0,\ldots,d$ of $Y_2$. Select zero-based rows $0,2,\ldots,13$ and the first 13 columns. After restoring the weight factors in the columns and the shift-average factor $1/5$ in each row, the rational minor of the measured moments is $-475538627428352/3955078125$. This attains the upper bound of rank 13. [Rank comparison for the three models](../scripts/audit_rank_controls.py)

If the same independent noise is added to both observations and has the requisite finite moments, binomial expansion preserves the lower-order equalities and the first nonzero moment difference. These results concern one-dimensional discrete folds. Three-dimensional Fourier slices and physical microscope projections require separate models.

For $L=6,8,\ldots,16$, [verify_pmra.py](../scripts/verify_pmra.py) checks every low-order projected tensor entry for the two- and three-conformation examples, the higher-order witnesses above, and the general contraction identities on an antisymmetric polynomial basis for $m=4,6,8$. It also independently checks 329 symmetric odd-length projected entries at $L=15$ and the fifth-order formula at $15,45,75$.

### Final review of the original report and starting points for Lean 4 formalization

| Statement | Available evidence | Suggested starting point for formalization |
|---|---|---|
| Generic ranks, locally one-dimensional fiber, and known-weight comparison in Theorem 1 | Global Schur upper bound, integer and rational minors, positive rational witness | **Ready for formalization.** Prove the explicit minors, then use Vandermonde and block elimination. Invoke the constant rank theorem separately for the local dimension of the generic real fiber. |
| Local thresholds for ten $(L,K)$ pairs | Matrix dimensions or the Schur upper bound. The integer matrix minors in the JSON can be reconstructed by enumerating orbits. | **Ready for formalization.** A nonzero residue modulo 101 certifies nonvanishing. |
| Half-turn and projection witnesses for finite $K,L$, and the odd-length CRT example | Vanishing integer or cyclotomic polynomial remainders, explicit nonvanishing one order higher, and exhaustive orbit matching for each rational example | **Ready for formalization.** Check the $K=2,L=8$ and odd-length $K=2,L=15$ examples first. |
| Half-turn theorem for arbitrary $K$, minimum real field, and dense odd-axis spectral criterion | Proofs uniform in the parameters, with supplementary scripts checking finite examples or lemmas. The odd-length Freiman argument uses only nonzero frequencies. | **Ready for final mathematical review.** In Lean, separate the finite-group average, anchor readout, separation by interpolation, Newton identities, and cyclotomic degree into independent lemmas. |
| Sufficient bounds for generic global demixing and higher-order distinctions under the actual pMRA projections | Hankel–Vandermonde demixing by DC. For real $D_5$, one fourth-order mixture scalar and seven nonzero subset sums separate the two single-conformation candidate orbits in the mixture. Other applicable lengths use the single-signal separation theorem. The projection argument uses an explicit pullback polynomial. | **Ready for final mathematical review.** For $D_5$ one can separately formalize the five-element phase kernel, the fourth-order increment identity, and the common witness to the seven conditions. Projection pushforward and small witnesses can be formalized independently. |

The rank upper bounds, field obstruction, and distance bounds in Sections 10 and 11, and the projected contractions in Section 12, received an independent cross-check in this review. The review restricted the minimum field to the coordinate field of the individual conformations and used the actual scaled anchor value for the Nyquist amplitude. All new scripts were run locally. The commands below read the default Jacobian certificate without modifying it. At the time of this report, “verified” meant that an exact Python check or the stated mathematical argument was available. For results formalized subsequently, see the [repository theorem index](../README.md).

```sh
python3 -B scripts/check_generic_jacobian.py
python3 -B scripts/audit_d5_branches.py
python3 -B scripts/audit_rank_controls.py
python3 -B scripts/verify_general_halfturn.py
python3 -B scripts/verify_odd_parity.py
python3 -B scripts/verify_pmra.py
```

**Priority and open questions.** At the time of the targeted literature search, prior work included secant methods for generic heterogeneous orbit recovery, matrix rank constraints for finitely supported measures, tight designs on ellipses, and single-conformation theory for both projections. We had not identified an explicit treatment of the complete three-conformation $D_5$ case giving the three independent relations for the fourth-order image, rank 16, and the fifth-order threshold together. The minimum-field theorem covers only the specified anchor and half-turn swap model. For even lengths and $K\ge4$, neither a construction nor an impossibility theorem is known here for **equal-weight rational counterexamples unrestricted by this model**. The two additional lengths attaining full rank at order three do not imply full rank at all larger lengths. The results do not assume that each conformation of a generic mixture has been centered or that its mass is fixed. Either operation changes the parameter space and removes the DC information used for demixing. Establishing publication priority still requires a formal literature search and peer review. [Bandeira et al., heterogeneous orbit recovery](https://arxiv.org/abs/1712.10163)
