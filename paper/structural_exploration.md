# Low-order moments, generic fibers, and projections in heterogeneous rotation and reflection models

**Main results.** In the continuous model with two nonzero harmonics and three components of unknown weights, quotienting by the rotation of each component separately leaves 14 parameters. The $O(2)$-invariant moments through order four have 15 linearly independent coordinates and generic rank **12**. We explicitly parametrize the two-dimensional fiber. Under $SO(2)$ the same signal model has 17 moment coordinates and generic rank **14**. Thus the generic ambiguity introduced by reflection persists after removing aliasing modulo 5, and the fiber itself admits an explicit description. Section 2 gives the fourth-order rank formula for any number of components.

Two further results hold for infinitely many signal lengths. First, the bandlimited sampled model with three harmonics and three components of unknown weights has the same reflection defect for every $L\ge13$. Second, odd-length folding in pMRA preserves the information in **the entire space of dihedral invariant tensors through order four** for every odd $L\ge11$ and every heterogeneous mixture. The first result concerns a subrepresentation. The second applies to the full signal space. Section 4 gives four genuinely defective fourth-order cases in the full discrete signal space and determines the scope of the Gram mechanism responsible for them.

The original Lean project was preserved separately at commit `6d4652d7df93b64ed43912bdb9de29448fff5bf9`. Its formal result for $D_5,K=3,d=4$ is that the rank is **at most 16 everywhere and equals 16 on a nonempty principal open set**. The theorems added when this report was written come with mathematical proofs and executable certificates. The [repository theorem index](../README.md) records the scope of the subsequent Tier 1B and 1C formalizations. [Original main theorem in Lean](../Tier1/MainTheorem.lean) · [Original index of theorems and certificates](../theorem_map.md)

## 1. Models, dimensions, and interpretation of the certificates

Write $T_j=\sum_i w_i\int_G (g x_i)^{\otimes j}\,dg$, with normalized Haar measure and $w_i>0,\ \sum_iw_i=1$. The number $N=N_{\rm inv}(d)$ counts all **linearly independent coordinates** of $T_1,\ldots,T_d$, excluding the constant. It can exceed the algebraic dimension of the moment image. Write $n=N_{\rm param}$, $r=\operatorname{rank}_{\rm gen}J$, and $\delta=\min(n,N)-r$. We call a case genuinely defective precisely when $N\ge n$ and $r<n$. The generic fiber dimension is $n-r$ and the left nullity is $N-r$. These two differences and the rank defect measure distinct quantities. Full column rank implies generic local identifiability. Label permutations and reflections give finite ambiguities.

- Write the continuous model as $s+\sum_{j=1}^M(z_j e^{ij\theta}+\bar z_j e^{-ij\theta})$. Rotations act independently on each component. A local slice is obtained by taking $z_1>0$ real. For known weights, $n=2MK$. Unknown weights add $K-1$ parameters. In either case the raw parameter count is $n+K$. In signal coordinates before taking the quotient, the raw fiber dimension increases by $K$. The known-weight certificates use $w_i=i/\sum_{j=1}^K j$. Replacing these weights by any fixed positive weights rescales each signal-derivative column by a nonzero factor. The components may have different DC terms, and all observations are raw moments.
- On the full real signal space of the finite groups $C_L,D_L$, unknown weights give $n=K(L+1)-1$. A basis consists of **orbit sums** of coordinate monomials under shifts, or under shifts and reversal. The orbits have disjoint supports, so their sums are linearly independent in each degree. Group averaging only changes their nonzero normalization factors.
- In pMRA a uniformly random shift is followed by folding. For odd $L=2q+1$ the observations are $x_{j-\ell}+x_{-j-\ell}$ for $1\le j\le q$. This fold omits the fixed point. For even $L=2h$ the observations are $x_{j-\ell}+x_{-1-j-\ell}$ for $0\le j<h$. To compare capacities at even lengths, we quotient each component by the alternating Nyquist vector, giving $n=KL-1$. In the full time-domain model at even length, this direction is always unidentifiable, and the raw parameter count is $K(L+1)-1$. For pMRA we compute $N$ degree by degree by row-reducing the coefficient matrix of the pulled-back observation polynomials over $\mathbb Q$. [Odd-length model](https://arxiv.org/html/2605.25533v1#S2.SS1) · [Even-length model](https://arxiv.org/html/2606.11701v1#S3)
- For the continuous-group basis, complexify and enumerate the frequency multisets $(m_1,\ldots,m_j)$ with sum zero. Conjugation negates all frequencies simultaneously. The real part of each conjugate pair of monomials gives one $O(2)$ coordinate. The $SO(2)$ model also retains the imaginary part for pairs that are not self-conjugate. Both real and imaginary parts are polynomials with rational coefficients in the real Fourier coordinates.

**Certifying generic rank from one point.** The scripts differentiate the polynomials at deterministic rational points with positive weights. They report row and column indices for the scaled Jacobian and the residue of a nonzero minor modulo $p=1000003$. For continuous models they also compute the integer determinant of the same minor before reduction. A nonzero minor bounds the generic rank from below in characteristic zero. Upper bounds come from the parameter count, the dimension of the linear tensor space, or the Gram and DC relations proved below. Each of the 256 records attains its corresponding upper bound. The parameter domain contains an open set, so the Zariski-generic rank holds on an open dense subset of the corresponding real model with positive weights.

## 2. A generic rank theorem for the continuous groups and a two-dimensional fiber <a name="L20"></a>

<a name="L22"></a>**Theorem 1 (two harmonics, arbitrary $K\ge1$).** For $K=1$ the weight is 1, and the moments through order four have generic rank 4. For $K\ge2$ write $h=\max(5-K,0)$ and $e_K=\min(4,2K-1)-\min(4,K)$. The generic rank of the first four mixture moments under $O(2)$ is
$$
r=15-\binom{h+1}{2}-\mathbf 1_{\rm fixed\ weights}\, e_K .
$$

| Weights | $K=1$ | $K=2$ | $K=3$ | $K=4$ | $K\ge5$ |
|---|---:|---:|---:|---:|---:|
| Unknown | 4 | 9 | 12 | 14 | 15 |
| Arbitrary known positive weights | 4 | 8 | 11 | 14 | 15 |

At $K=4$ the generic rank is 14 for either weight model. **Saturation first occurs at $K=5$.** From this point onward the generic rank equals the total number of observation coordinates, 15. [Rational rank checks at the boundary](../scripts/audit_real_fiber.py)

**Proof.** Let $P=|z_1|^2, Q=|z_2|^2, C=\Re(z_1^2\bar z_2)$. The rotation invariants are generated by $s,P,Q,U=z_1^2\bar z_2,\bar U$. Pairing opposite frequencies leaves only powers of $U$ or its conjugate. We have $U\bar U=P^2Q$, and reflection exchanges $U,\bar U$. The reflection-invariant ring is therefore $\mathbb R[s,P,Q,C]$, with weighted degrees $1,2,2,3$. These four orbit coordinates are independent on the open set $P,Q>0,C^2<P^2Q$. There are 15 nonconstant monomials through order four. Of these, 13 involve only $s,P,Q$, and the remaining two are $C,sC$. For $K=1$ the moments directly give the four independent coordinates $s,P,Q,C$. All other observations are polynomials in them, so the rank is 4. For $K\ge2$, fix the first three orbit coordinates and suppose the $s_i$ are pairwise distinct. The expectations of the last two monomials then contribute two independent dimensions as the $C_i$ vary.

We first calculate the phase-independent part for any $m\ge1$ independent quadratic powers $P_1,\dots,P_m$. There are $N_{\rm pf}=4+3m+\binom{m+1}{2}$ observations, comprising four DC moments, $\mathbb E[s^jP_a]$ for $0\le j\le2$, and $\mathbb E[P_aP_b]$. Fix $s_i,w_i$ and write $A_{ij}=\sqrt{w_i}s_i^j\ (j=0,1,2)$, $Y_{ia}=\sqrt{w_i}P_{ia}$, and $H=A^TA,B=A^TY,D=Y^TY$. If $K\ge3$, then $A$ has full column rank and $B$ is arbitrary. Taking coordinates $Z$ for the projection of $Y$ onto the orthogonal complement of the column space of $A$ gives
$$
D-B^TH^{-1}B=Z^TZ,\qquad Z\in\mathbb R^{(K-3)\times m}.
$$
The maximal-rank stratum of the positive semidefinite Gram matrices has codimension $g=\binom{\max(0,m+3-K)+1}{2}$ in the space of symmetric matrices. For example, once an invertible principal block is chosen, the remaining entries of its Schur complement give independent equations. Since $H$ depends only on observed DC moments, varying $s_i,w_i$ adds only the dimension of the DC moments beyond the dimension of this stratum. The first four DC moments have generic rank $\min(4,2K-1)$ for unknown weights and $\min(4,K)$ for fixed weights. The former follows from the confluent Vandermonde matrix including the total-mass constraint. The latter follows from the derivatives $j w_i s_i^{j-1}$. Positivity of the powers is an open condition. If $K=2$, use $1,s$ as a basis. With the two support points and their weights fixed, each power contributes two dimensions. The matrix $H_2=(\mu_{i+j})_{0\le i,j\le1}$, where $\mu_j=\mathbb E[s^j]$, together with the third DC moment determines the quadratic support polynomial. The bordering equations then determine the fourth DC moment, $\mathbb E[s^2P_a]$, and all $\mathbb E[P_aP_b]$. Both cases therefore give $r_{\rm pf}=N_{\rm pf}-g-\mathbf 1_{\rm fixed\ weights} e_K$. Substituting $m=2$ and adding the two remaining dimensions proves the claim. The script also checks the minors on the phase-independent stratum for $m=2,3$ and $K=1,\ldots,8$. [Exact computation and symbolic fiber checks](../scripts/scan_continuous.py)

**Two free parameters for the generic fiber.** Take $M=2,K=3$ with unknown weights, let $\mu_j=\mathbb E s^j$ with $0\le j\le4,\mu_0=1$, and write $L_\mu(t^j)=\mu_j$. If the three DC terms are distinct, the monic support cubic $F=t^3+a t^2+b t+c$ must satisfy $L_\mu(F)=L_\mu(tF)=0$. These are two independent linear equations. If $q_2$ is the monic quadratic orthogonal to $1,t$, all solutions are **$F_u=F_0+u q_2$**. In a neighborhood the three real roots remain distinct. The Vandermonde equations for $\mu_0,\mu_1,\mu_2$ determine their weights, and the support recurrence gives the required $\mu_3,\mu_4$.

Write each power as a quadratic interpolating polynomial on the roots. The coefficient matrix is already fixed by $H^{-1}B$, so after the roots move one evaluates the same polynomials at the new roots. The expected products of powers require only $\mu_0,\ldots,\mu_4$. Similarly the quadratic interpolant for the real phase coordinate satisfies only the two conditions $\mathbb EC,\mathbb E[sC]$, so all solutions have the form **$C_v=C_0+v q_2$**. The two parameters are independent. Conversely, the coefficients of the unlabeled support polynomial and the interpolant recover $u,v$. These give rational coordinates on the generic fiber of the unlabeled algebraic orbit quotient. In the real model, real roots, positive weights, and the conditions $P,Q>0$ and $C^2<P^2Q$ for every component define the corresponding semialgebraic open subset. Even when $u,v$ are rational, extracting the roots and recovering labeled signals can require an algebraic field extension. At a rational witness the script checks the two-parameter identities for all 15 moments using polynomial remainders modulo $F_u$.

<a name="L46"></a>**A feasible real rectangle.** For the rational witness below, use the centered coordinate $t=s-513$. The original support points are $-1,0,1$. Then $F_0=t^3-t$ and $q_2=t^2-t/5-3/5$. A single fourth-order moment fiber contains the entire image of the closed rectangle
$$
|u|\le \tfrac1{1000},\qquad |v|\le 1
$$
under this parametrization. At each point of the rectangle, $F_u$ has opposite signs at the endpoints of each of the three intervals centered at $-1,0,1$ with radius $1/100$. Hence each interval contains exactly one simple root. Substituting the rational root intervals into the Lagrange weight formula and the interpolants for $P,Q,C_v$ gives $w_i>3/20$, $P_i>192$, $Q_i>133$, and $P_i^2Q_i-C_i^2>17\,000\,000$ for each component. These bounds also hold on the boundary of the rectangle. Taking $z_{1,i}=\sqrt{P_i}$, $\Re z_{2,i}=C_i/P_i$, and $\Im z_{2,i}=\sqrt{Q_i-(C_i/P_i)^2}$ gives real signals. [Rational interval and interpolation checks](../scripts/audit_real_fiber.py)

The $SO(2)$ model has two additional observations through order four, $\mathbb E\Im U,\mathbb E[s\Im U]$. Take $(s,z_1,\Re z_2,\Im z_2)$ for the three components to be $(512,14,2,22),(513,21,21,19),(514,20,1,12)$, respectively, and take $w=(1,2,3)/6$. With unknown weights the $12\times12$ Jacobian minor for $O(2)$ and the $14\times14$ minor for $SO(2)$ have residues $370172$ and $51725$ modulo $1000003$, respectively, using the integer column scalings in the script. For $O(2)$ the fourth-order rank is 11 out of 12 with three fixed weights and 12 out of 14 with unknown weights. Both models have full column rank at order five. These comparisons all quotient by the independent component rotations.

A common upper bound applies throughout the continuous-model scan. Let $c_d=\max(0,d-K)$ for known weights and $0$ for unknown weights. When $d\ge4,K\ge3$, set $g_d=\binom{\max(0,M+3-K)+1}{2}$, and otherwise set $g_d=0$. Then $r\le\min(n,N-g_d-c_d)$. The Gram relations from the fourth-order power block eliminate distinct coordinates corresponding to products of powers. The fixed-weight DC relations involve only pure DC terms, so both deductions apply simultaneously. For both groups, the nonzero minor in each row of the $M,K,d$ grid attains this bound. In particular, every fifth-order case has full column rank.

### Summary of the continuous-model scan

The entries of each vector are ordered by $d=1,2,3,4,5$. The first table gives the dimension in each homogeneous degree and the cumulative dimension. The second gives generic ranks. Appendix A lists $n,N,r,\delta$ for every grid point.

| Group | $M$ | Dimensions by degree | Cumulative $N$ |
| --- | --- | --- | --- |
| $O(2)$ | 2 | 1, 3, 4, 7, 9 | 1, 4, 8, 15, 24 |
| $SO(2)$ | 2 | 1, 3, 5, 8, 12 | 1, 4, 9, 17, 29 |
| $O(2)$ | 3 | 1, 4, 6, 14, 21 | 1, 5, 11, 25, 46 |
| $SO(2)$ | 3 | 1, 4, 8, 18, 32 | 1, 5, 13, 31, 63 |

| Group | $M$ | $K$ | Unknown weights, $n$ | Unknown weights, $r$ | Known weights, $n$ | Known weights, $r$ |
| --- | --- | --- | --- | --- | --- | --- |
| $O(2)$ | 2 | 2 | 9 | 1, 4, 8, 9, 9 | 8 | 1, 4, 7, 8, 8 |
| $O(2)$ | 2 | 3 | 14 | 1, 4, 8, 12, 14 | 12 | 1, 4, 8, 11, 12 |
| $O(2)$ | 2 | 4 | 19 | 1, 4, 8, 14, 19 | 16 | 1, 4, 8, 14, 16 |
| $SO(2)$ | 2 | 2 | 9 | 1, 4, 9, 9, 9 | 8 | 1, 4, 8, 8, 8 |
| $SO(2)$ | 2 | 3 | 14 | 1, 4, 9, 14, 14 | 12 | 1, 4, 9, 12, 12 |
| $SO(2)$ | 2 | 4 | 19 | 1, 4, 9, 16, 19 | 16 | 1, 4, 9, 16, 16 |
| $O(2)$ | 3 | 2 | 13 | 1, 5, 11, 13, 13 | 12 | 1, 5, 10, 12, 12 |
| $O(2)$ | 3 | 3 | 20 | 1, 5, 11, 19, 20 | 18 | 1, 5, 11, 18, 18 |
| $O(2)$ | 3 | 4 | 27 | 1, 5, 11, 22, 27 | 24 | 1, 5, 11, 22, 24 |
| $SO(2)$ | 3 | 2 | 13 | 1, 5, 13, 13, 13 | 12 | 1, 5, 12, 12, 12 |
| $SO(2)$ | 3 | 3 | 20 | 1, 5, 13, 20, 20 | 18 | 1, 5, 13, 18, 18 |
| $SO(2)$ | 3 | 4 | 27 | 1, 5, 13, 27, 27 | 24 | 1, 5, 13, 24, 24 |

## 3. Consequences of the continuous results for infinitely many sampling lengths <a name="L82"></a>

<a name="L84"></a>Let $V_{M,L}\subset\mathbb R^L$ denote the space of real sampled signals whose spatial frequencies lie in $0,\pm1,\ldots,\pm M$. **Alias-free transfer lemma.** If $L>dM$ and $L>2M$, averaging in this representation agrees through order $d$ for $C_L$ and $SO(2)$, and for $D_L$ and $O(2)$. A Fourier monomial survives discrete averaging precisely when $\sum_j m_j=0\bmod L$. The frequency sum has absolute value at most $dM$, so this condition is equivalent to an integer sum of zero. Both reflections act by simultaneous conjugation. On this subspace, the sampling map is invertible onto its image.

Consequently, for **every $L\ge13$**, three components in $V_{3,L}$ with unknown weights have 23 raw parameters. Through order four, $C_L$ gives $N=31,r=20$ and $D_L$ gives $N=25,r=19$. Three of the four dimensions of the dihedral fiber are continuous rotations invisible to the low-order moments. Removing them leaves one dimension. With fixed weights $O(2)$ has rank 18 out of 18, so this additional one-dimensional motion must vary the weights. These generic ranks are all computed in real Fourier coordinates on the bandlimited space $V_{3,L}$. [Sampling checks](../scripts/scan_discrete.py)

**The boundary at $L=12$.** The only new nonzero frequency sums at order four are $\pm12$, arising from $\pm(3,3,3,3)$. Thus $D_{12}$ acquires the additional observation $\mathbb E\Re(z_3^4)$, giving cumulative dimension $N=26$. The $C_{12}$ model also acquires $\mathbb E\Im(z_3^4)$, giving cumulative dimension $N=33$. The three-component dihedral model on $V_{3,12}$ has the following three parameter spaces.

| Fourth-order $D_{12}$ parameter space | Parameter count $n$ | Generic rank $r$ | Nullity $n-r$ | Witness minor modulo $1000003$ |
|---|---:|---:|---:|---:|
| Free absolute phases, unknown weights | 23 | 20 | 3 | 600748 |
| Free absolute phases, fixed weights | 21 | 19 | 2 | 150623 |
| Each component restricted by $\Im z_1=0,\ \Re z_1>0$, unknown weights | 20 | 20 | 0 | 108584 |

In the first two rows, one additional real observation raises the alias-free rank bounds of 19 and 18 to 20 and 19, respectively. The parameter count of 20 bounds the rank in the third row. The minors in the table attain each upper bound. Continuous rotation changes $\Re(z_3^4)$ here, so the third row represents a signal submodel with fixed absolute phases. For comparison, the full bandlimited $C_{12}$ model with unknown weights has 23 parameters. Two additional real observations increase the alias-free upper bound of 20 to 22, and the nonzero minor $294424\bmod 1000003$ attains this bound. [Boundary ranks and minors](../scripts/audit_bandlimit_boundary.py)

The bandlimited $D_L$ model with unknown weights has no fourth-order aliasing and has generic rank 19 for all $L\ge13$. At the adjacent length $L=12$, aliasing raises the generic rank to 20. Thus **13 is the sharp length threshold for absence of fourth-order aliasing and stabilization of the generic rank at 19**. At $L=12$ the three-dimensional kernel intersects the fixed-weight tangent space in only two dimensions, so the generic fiber already contains a direction that varies the weights.

## 4. Fourth-order defects and third-order capacity in the full discrete space <a name="L100"></a>

<a name="L102"></a>**Theorem 2 (complete classification of defects forced by the Gram constraint).** Among all $L\ge5,K\ge2$, the four cases in the table are exactly the $D_L$ models on the full space $\mathbb R^L$ for which the fourth-order Gram bound on the quadratic powers implies a genuine defect. Minors certify the generic rank in all four cases.

| $L,K$ | $n$ | $N$ | $r$ | $n-r$ | $N-r$ | Jacobian minor modulo $1000003$ |
|---|---:|---:|---:|---:|---:|---:|
| 5,3 | 17 | 19 | 16 | 1 | 3 | 602853 |
| 6,4 | 27 | 28 | 25 | 2 | 3 | 513523 |
| 7,4 | 31 | 33 | 30 | 1 | 3 | 929476 |
| 8,5 | 44 | 45 | 42 | 2 | 3 | 630070 |

**Proof.** Let $m=\lfloor L/2\rfloor$. The zero-frequency term $s$ and the $m$ quadratic powers are algebraically independent. At even length the last power is the square of the Nyquist coefficient. In a rational basis for the space, one may replace the corresponding quadratic coordinates by $s^2$ and the autocorrelations at lags $0,\ldots,m-1$. The missing lag follows because the sum of all autocorrelations is $s^2$. For $v=(1,s,s^2,P_1,\ldots,P_m)^T$ we have
$$
G=\mathbb E[vv^T],\qquad \mathrm{rank}(G)\le K,\qquad
g(K)=\binom{\max(m+3-K,0)+1}{2}.
$$
On a nonempty open set, the evaluation matrix of the first $\min(K,m+3)$ features has full column rank because these features are linearly independent polynomials. The corresponding principal block is invertible. The $g(K)$ upper-triangular entries of the remaining Schur complement determine distinct moment coordinates, including products involving $s^2$ when $K=2$. Their independence follows from algebraic independence of $s,P_1,\ldots,P_m$. Thus the generic rank is at most $\min(n,N-g(K))$. The script enumerates the orbit counts for $5\le L\le22$ and tests $N\ge n>N-g(K)$. For $L\ge23$ we have $K\ge m+3\Rightarrow g=0$. In the range $2\le K\le m+2$, $n+g(K)$ increases with $K$ and is at most $(m+2)(L+1)$. The number of orbits of homogeneous quartic monomials alone is at least
$$
\frac{1}{2L}\binom{L+3}{4}\ \ge\ \frac{(L+4)(L+1)}2\ \ge\ (m+2)(L+1)
$$
(comparing the first and middle expressions reduces to $L^2-19L-90\ge0$). This excludes further genuine defects forced by this mechanism. The classification concerns **this upper bound**. Whether independent mechanisms produce defects at other lengths remains open.

All 20 cases in the fourth-order grid attain this upper bound. At $D_5,K=4$ the fifth-order rank is already the full column rank $23/23$, and the sixth-order rank remains 23, with $N=61$. The generic sixth-order fiber for four components is zero-dimensional. Three other fourth-order cases, $D_5,K=4$, $D_6,K=5$, and $D_7,K=5$, fall short of full row rank but have $N<n$. Appendix B gives all fourth-order results and the additional fifth- and sixth-order calculations. [Orbit and left-kernel certificates](../scripts/scan_discrete.py)

**Third-order capacity.** Let $K_{\max}$ be the largest number of components for which the model with unknown weights has generic full column rank on the observable parameter quotient. For every model with $6\le L\le16$, the scan runs from $K=1$ to the first point beyond the dimension bound. All cases attain $\min(n,N)$, and larger $K$ already give $n>N$. Thus this range contains no genuine third-order defect. The capacity for the full $D,C$ models and the odd-length projection is $\lfloor (N+1)/(L+1)\rfloor$. The observable capacity for the even-length projection is $\lfloor(N+1)/L\rfloor$.

| $L$ | $N$ for $C_L$ | $K_{\max}(C)$ | $N$ for $D_L$ | $K_{\max}(D)$ | $N$ for pMRA | $K_{\max}(\Pi)$ | Capacity gap $C-D$ | Capacity gap $D-\Pi$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 6 | 15 | 2 | 12 | 1 | 9 | 1 | 1 | 0 |
| 7 | 17 | 2 | 13 | 1 | 13 | 1 | 1 | 0 |
| 8 | 21 | 2 | 16 | 1 | 12 | 1 | 1 | 0 |
| 9 | 25 | 2 | 18 | 1 | 18 | 1 | 1 | 0 |
| 10 | 29 | 2 | 21 | 2 | 17 | 1 | 0 | 1 |
| 11 | 33 | 2 | 23 | 2 | 23 | 2 | 0 | 0 |
| 12 | 39 | 3 | 27 | 2 | 22 | 1 | 1 | 1 |
| 13 | 43 | 3 | 29 | 2 | 29 | 2 | 1 | 0 |
| 14 | 49 | 3 | 33 | 2 | 28 | 2 | 1 | 0 |
| 15 | 55 | 3 | 36 | 2 | 36 | 2 | 1 | 0 |
| 16 | 61 | 3 | 40 | 2 | 34 | 2 | 1 | 0 |

If recovery is required for the original signals before taking the quotient, the even-length pMRA capacity is zero for every even length in the table. For example, at $L=12$ the capacities for $C_L$, $D_L$, and observable pMRA are 3, 2, and 1, respectively. Section 5 proves that for odd $L\ge7$ the projection and the full dihedral model have the same third-order capacity. If the counting criterion is applied instead to the parameter count $n_{\rm raw}$ before taking the quotient, then $r_{\rm raw}=r$ and $\delta_{\rm raw}=\min(N,n_{\rm raw})-r$. For $K=1$ at every even length in the table, and for $L=16,K=2$, the criterion is met because each component contributes one invisible right-kernel direction. These additional cases come from the known projection kernel.

## 5. When does odd-length pMRA preserve the entire invariant moment tensor? <a name="L142"></a>

<a name="L144"></a>**Theorem 3 (linear recovery in each degree).** Let $\Pi$ be the odd-length fold of Section 1. On the full space $(\operatorname{Sym}^j\mathbb Q^L)^{D_L}$ the map $T\mapsto\Pi^{\otimes j}T$ is injective for $j=1,2,3$ at every odd $L\ge7$, and for $j=1,2,3,4$ at every odd $L\ge11$. It therefore has a rational left inverse on its image. For any $K$, weights, and DC terms, including coincident or distinct DC terms across components, the corresponding raw moments in each model recover those of the other by linear maps. Hence the models have identical fibers and Jacobian ranks. Since $\Pi R=\Pi$, averaging over shifts and then folding gives the pushforward of the full dihedral moment. It remains to recover the original tensor from the folded data.

**Fourier reduction.** Regard the tensor as a homogeneous contraction polynomial in a test vector $t$. Folding only gives its restriction to $t=\Pi^T y$. On the space of all reflection-even test vectors take Fourier variables $u_i=u_{-i}$ for $0\le i\le q$, then impose $t_0=0$, equivalently $u_0=-2\sum_{i=1}^q u_i$. The group-invariant contraction contains only monomials whose signed frequency sum is $0\bmod L$. Through degree 4, each multiset of absolute frequencies can arise from at most one dihedral orbit. Indeed, two sign assignments differ in at most two positions after a possible global sign reversal. The sum over the flipped positions must vanish because $2$ is invertible modulo an odd number. A single flipped position must have frequency zero. Two flipped positions must have opposite frequencies, so the flip merely permutes them. Thus restriction to reflection-even tests alone does not merge coordinates. We need only check whether eliminating $u_0$ loses coefficients.

**Through order three.** Order one is immediate. The quadratic form is $a u_0^2+\sum b_i u_i^2$, and after substitution the coefficient of $u_1u_2$ recovers $a$. The cubic form is
$$
a u_0^3+u_0\sum_i b_i u_i^2+
\sum_{I\in\mathcal I_3} c_I u^I,
$$
where $\mathcal I_j$ consists of multisets of $j$ absolute indices from $1,\ldots,q$ admitting a zero-sum choice of signs. Absorb powers of $-2$ into the coefficients and write $S=\sum u_i$. Suppose the restriction vanishes. For each $i$ choose $j\notin\{i,|2i|_L\}$, where $|k|_L=\min(k\bmod L,(-k)\bmod L)$. Then $u_i^2u_j$ is nonresonant, and its coefficient gives $3a+b_i=0$. Also $u_1^3$ is nonresonant, so $a+b_1=0$. Each remaining $c_I$ vanishes separately. The choices above are possible for $q\ge3$. At $L=5$ exactly one homogeneous cubic dimension is lost.

**Order four.** After eliminating $u_0$ and absorbing the column scalings, the quartic form on reflection-even test vectors has the following form.
$$
a S^4+\sum_i b_i S^2u_i^2+
\sum_{I\in\mathcal I_3} c_I S u^I+
\sum_{J\in\mathcal I_4} e_J u^J .
$$
First let $q\ge13$ and suppose this polynomial vanishes identically.

1. Consider $u_1u_2u_4u_8$. No three or four of these indices admit a zero-sum choice of signs. The largest index exceeds the sum of the smaller ones, and their total is $15<L$. Hence $24a=0$.
2. Fix $i$, choose $j\notin\{i,|2i|_L\}$, and then choose $k$ outside $i,j,|2i|_L,|i\pm j|_L,|2i\pm j|_L$. At most seven values are excluded. Neither the full multiset $(i,i,j,k)$ nor any of its three-element submultisets is resonant, giving $2b_i=0$.
3. Fix a resonant triple $I$. Choose another index $t$ outside the following set of at most twelve values. It consists of the at most three indices in $I$, the at most six absolute signed sums formed from two entries, and the at most three nonzero absolute signed sums of all three entries (one of the four candidates is zero). The monomial $u^I u_t$ receives a contribution from only one coefficient $c_I$ in the third term, so $c_I=0$. Finally $e_J=0$ for each remaining coefficient.

Finite integer certificates complete the proof for the remaining odd lengths $11\le L\le25$. From the displayed polynomial take all rows outside $\mathcal I_4$ and the columns for $a,b_i,c_I$. At each length select the rows in pivot order modulo $1000003$, retain all columns, and compute the determinant of the resulting square matrix over $\mathbb Z$. The table retains the sign for this row order. The coefficients $e_J$ are then read from an identity block. For $L=5,7,9$, row-reducing the same matrix over $\mathbb Q$ gives **homogeneous** fourth-order projection nullities **5, 5, and 2**, respectively. The Fourier reduction first proves injectivity over the complex numbers. The time-domain map and invariant space are defined over $\mathbb Q$, so the rank and left-inverse conclusions also hold over $\mathbb Q$. [Finite boundary cases and minor computation](../scripts/scan_projected.py)

| Odd $L$ | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Number of columns to recover | 16 | 21 | 27 | 33 | 40 | 48 | 56 | 65 |
| Integer minor $\det_{\mathbb Z}$ | $-256$ | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 |
| Nonzero minor modulo $1000003$ | 999747 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 |

<a name="L175"></a>**Time-domain kernel bases at small lengths.** For $L=5,7,9$ the triples consisting of the fourth-order folding matrix shape, its rank over $\mathbb Q$, and its nullity are $(5\times10,5,5)$, $(15\times20,15,5)$, and $(35\times35,33,2)$, respectively. Running `python3 -B scripts/audit_fold_kernel.py --basis` prints the orbit representatives and a full rational kernel basis for each length. Each column is labeled by the lexicographically least representative of a $D_L$ orbit of unordered index quadruples. The coordinates of a basis vector give the common tensor entry on each orbit. For each basis vector and each ordered folded output, the script checks directly that the sum of $2^4$ terms is zero. The rational rank certifies completeness of the basis. [Time-domain kernel bases and eight integer minors](../scripts/audit_fold_kernel.py)

For odd-length pMRA at the specified lengths $L=5,7,9,11$, the cumulative dimensions through order three are $8,13,18,23$. Through order four they are $13,28,51,79$, respectively. All 24 cases for $K=2,3,4$ attain $\min(n,N)$. For example, at $L=7,K=4$ the full $D_7$ model has rank 30 from 33 coordinates and 31 parameters. Folding leaves 28 coordinates and gives rank 28. The loss of linear observations alone removes this case from the counting criterion for a genuine defect. Appendix C gives the individual results.

At order six there is a phase-dependent **linear projection kernel**. In test variables, let $U=z_1^2\bar z_2$. Then $(\Im U)^2$ is a nonzero dihedral-invariant sextic that vanishes on every reflection-even test vector for odd $L\ge5$. This counterexample concerns the tensor space. Whether an actual mixture fiber at fixed $K$ grows requires a separate argument.

**Earlier third-order results.** Theorem 3.1 of Balanov, Katz, Bendory, and Edidin proves that for odd $L\ge7$ the first three projected moments determine the dihedral orbit of a single signal with full spectrum at nonzero frequencies, under their Assumption 3.6. They obtain its DC term from the first moment and then pass to Fourier cosine coordinates. Their Proposition 3.3 relates the third moment in these coordinates to the real bispectrum. For the even-length model, Lemma 3.4 of Weicht and Wein gives the tensor pushforward in each degree. The even-length capacity table here uses the observable quotient by the Nyquist direction for their fold. [Balanov et al., Theorem 3.1 and Proposition 3.3](https://arxiv.org/html/2605.25533v1#S3) · [Weicht and Wein, Lemma 3.4](https://arxiv.org/html/2606.11701v1#S3.SS1)

**A degreewise inverse for raw tensors.** Theorem 3 linearly recovers the entire tensor $T_j$ from the single homogeneous raw projected tensor $\Pi^{\otimes j}T_j$ for each $j=1,2,3$ at odd $L\ge7$ and for $j=4$ at odd $L\ge11$. This rational left inverse depends only on $L,j$ and applies to every dihedral-invariant tensor. It therefore allows any number of components, arbitrary weights, and different DC terms. For example, the raw third-order projected tensor alone recovers mixed DC cross terms such as $\mathbb E[s|z_k|^2]$. The results for the continuous circle model concern the representation with one complex coefficient per harmonic.

## 6. Sources of the left nullspace

At a smooth point of the image, the gradient of an identity $F(y)=0$ satisfies $\nabla F(y)J=0$. A left null vector evaluated at a single point does not by itself establish a polynomial identity. We first give universal constraints, then verify that their gradients have rank $N-r$ at a generic point. Thus they span the generic conormal space.

| Genuinely defective case | $n$ | $N$ | $r$ | $N-r$ | Relations spanning the left kernel |
|---|---:|---:|---:|---:|---|
| $O(2),M=2,K=2$, known weights, order three | 8 | 8 | 7 | 1 | Fixed-weight DC |
| $O(2),M=2,K=3$, unknown weights, order four | 14 | 15 | 12 | 3 | 3 Gram bordering relations |
| $O(2),M=2,K=3$, known weights, order four | 12 | 15 | 11 | 4 | 3 Gram bordering relations and 1 fixed-weight DC relation |
| $O(2),M=3,K=3$, unknown weights, order four | 20 | 25 | 19 | 6 | 6 Gram bordering relations |
| $O(2),M=3,K=4$, known weights, order four | 24 | 25 | 22 | 3 | 3 Gram bordering relations |
| $D_5,K=3$ and $D_7,K=4$, order four | 17, 31 | 19, 33 | 16, 30 | 3 each | 3 Gram bordering relations |
| $D_6,K=4$ and $D_8,K=5$, order four | 27, 44 | 28, 45 | 25, 42 | 3 each | 3 Gram bordering relations |

- **Gram bordering relations.** If the $h_i$ form a kernel basis for $G$, independent conormals come from $h_i^T(dG)h_j$ for $i\le j$. These are the differentials of the corresponding Schur bordered determinants up to a nonzero factor. Using the rational autocorrelation basis, the discrete-model script verifies modulo $p$ that the vectors are independent and annihilate the full Jacobian on the left. The continuous-model script performs the same check over $\mathbb Q$. The bordered determinant identities follow from the Gram rank bound for all mixtures of $K$ atoms.
- **Fixed-weight DC relations.** Given distinct $s_i$, form normal vectors from the coefficients of $\int t^\ell\prod_i(t-s_i)\,dt$ for $\ell=0,\ldots,d-K-1$. They annihilate the fixed-weight DC derivative on the left. Algebraically, the $d$ DC moments are polynomially parametrized by only $K$ support variables, and the Vandermonde derivative of the first $K$ moments has full rank. At a generic smooth point in characteristic zero these vectors span the conormal space of the DC moment image. For example, at $K=2$ write the fixed weights as $\alpha,\beta$ and the second and third central moments as $c_2,c_3$. Then $\alpha\beta c_3^2=(\beta-\alpha)^2c_2^3$. For equal weights use the reduced relation $c_3=0$.
- **Scope.** In all nine genuinely defective cases, one can choose every independent normal vector to be phase-independent. Fixed weights introduce pure DC constraints that the unknown-weight Gram equations alone do not capture. Phases can nevertheless vary in the fiber, as illustrated by $v$ in Section 2. These conclusions describe the generic conormal space. Global generators of the ideal of relations may need separate treatment on singular strata. Within the third-order capacity range for the full discrete space and the odd-length projection grid surveyed here, no genuine defect requires a new phase relation.
- **Sixth-order comparison.** For $D_5,K=4$ take $F(x)=\sum_j x_j^3$ and the features $(1,s,s^2,s^3,F)$. Let $H=(\mathbb E s^{i+j})_{0\le i,j\le3}$ and $b_i=\mathbb E[s^iF]$. Then $\det(H)\mathbb E[F^2]=b^T\operatorname{adj}(H)b$. The polynomial $F$ contains $\Re(z_1^2\bar z_2)$, and $F^2$ has a nonzero term at twice the phase frequency. This phase-dependent sixth-order relation coexists with full column rank 23. Thus a phase relation and a loss of parameter rank beyond the dimension count are independent phenomena. [Sixth-order integer verification](../scripts/scan_discrete.py)

## 7. Scope of the paper and its formalization

One theme for the paper is **how reflection changes the generic fibers of heterogeneous moment maps**. Theorem 1 gives the exact rank for arbitrary $K$ and an explicit two-dimensional fiber for $K=3$. The three-harmonic version transfers the one-dimensional reflection defect after quotienting by rotations to infinitely many discrete sampling lengths. A second theme that stands as a separate theorem is **when odd-length folding preserves the entire tensor space**. Theorem 3 covers all $K$ on the full signal space. The four exact defects for the full $D_L$ model and their Gram classification provide a finite-group comparison. The existence of infinitely many genuine defects on the full $\mathbb R^L$ and a numerical formula for third-order capacity at arbitrary $L$ remain unproved here. The literature already provides general frameworks for heterogeneous secant dimensions and Jacobians of invariants as well as recovery theory for homogeneous single-signal models under dihedral and continuous groups. We make no claim of publication priority. [Bandeira et al. on heterogeneous orbit recovery](https://arxiv.org/abs/1712.10163) · [Edidin and Katz on dihedral and continuous groups](https://arxiv.org/pdf/2408.09599)

**Lean formalization plan in the original draft.** Finite integer data can be replayed for the nonzero grid minors, the Schur upper bounds for the four discrete defects, the alias-free frequency-sum lemma, and the odd-fold boundary minors at $11,\ldots,25$. The continuous-group formula for arbitrary $K$ and the generic fiber parametrization call for formalization of the orbit coordinates, the truncated moment recurrence, and the smooth open sets. The infinite-length part of the projection result calls for formalizing signed multisets and the count of nonresonant complementary indices. The original checkpoint is identified at the start of this report. The [repository theorem index](../README.md) gives the current coverage.

## 8. Reproduction and results by grid point

Run the following commands from the repository root. The first two generate the corresponding CSV files. By default, the third checks the distributed projection CSV row by row. Add `--write` to regenerate the table. All three programs use deterministic inputs. The CSV files record the zero-based row and column indices of the minors and their residues.

~~~sh
P=python3
"$P" -B scripts/scan_continuous.py
"$P" -B scripts/scan_discrete.py
"$P" -B scripts/scan_projected.py
~~~

[Continuous-group script](../scripts/scan_continuous.py) · [Continuous-group certificates](../data/continuous_results.csv) · [Discrete-group script](../scripts/scan_discrete.py) · [Discrete-group certificates](../data/discrete_results.csv) · [Projection script](../scripts/scan_projected.py) · [Projection certificates](../data/projected_results.csv)

### Appendix A. Continuous groups (120 cases)

| Model | $M$ | $K$ | Weights | $d$ | $n$ | $N$ | $r$ | $\delta$ | Genuine defect | Minor modulo $p$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $O(2)$ | 2 | 2 | Unknown | 1 | 9 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 2 | Unknown | 2 | 9 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 2 | Unknown | 3 | 9 | 8 | 8 | 0 | No | 357360 |
| $O(2)$ | 2 | 2 | Unknown | 4 | 9 | 15 | 9 | 0 | No | 172425 |
| $O(2)$ | 2 | 2 | Unknown | 5 | 9 | 24 | 9 | 0 | No | 172425 |
| $O(2)$ | 2 | 2 | Known | 1 | 8 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 2 | Known | 2 | 8 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 2 | Known | 3 | 8 | 8 | 7 | 1 | Yes | 714720 |
| $O(2)$ | 2 | 2 | Known | 4 | 8 | 15 | 8 | 0 | No | 655153 |
| $O(2)$ | 2 | 2 | Known | 5 | 8 | 24 | 8 | 0 | No | 655153 |
| $O(2)$ | 2 | 3 | Unknown | 1 | 14 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 3 | Unknown | 2 | 14 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 3 | Unknown | 3 | 14 | 8 | 8 | 0 | No | 864924 |
| $O(2)$ | 2 | 3 | Unknown | 4 | 14 | 15 | 12 | 2 | Yes | 370172 |
| $O(2)$ | 2 | 3 | Unknown | 5 | 14 | 24 | 14 | 0 | No | 224680 |
| $O(2)$ | 2 | 3 | Known | 1 | 12 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 3 | Known | 2 | 12 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 3 | Known | 3 | 12 | 8 | 8 | 0 | No | 864924 |
| $O(2)$ | 2 | 3 | Known | 4 | 12 | 15 | 11 | 1 | Yes | 118930 |
| $O(2)$ | 2 | 3 | Known | 5 | 12 | 24 | 12 | 0 | No | 843237 |
| $O(2)$ | 2 | 4 | Unknown | 1 | 19 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 4 | Unknown | 2 | 19 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 4 | Unknown | 3 | 19 | 8 | 8 | 0 | No | 864924 |
| $O(2)$ | 2 | 4 | Unknown | 4 | 19 | 15 | 14 | 1 | No | 757894 |
| $O(2)$ | 2 | 4 | Unknown | 5 | 19 | 24 | 19 | 0 | No | 997977 |
| $O(2)$ | 2 | 4 | Known | 1 | 16 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 2 | 4 | Known | 2 | 16 | 4 | 4 | 0 | No | 999555 |
| $O(2)$ | 2 | 4 | Known | 3 | 16 | 8 | 8 | 0 | No | 864924 |
| $O(2)$ | 2 | 4 | Known | 4 | 16 | 15 | 14 | 1 | No | 757894 |
| $O(2)$ | 2 | 4 | Known | 5 | 16 | 24 | 16 | 0 | No | 819781 |
| $SO(2)$ | 2 | 2 | Unknown | 1 | 9 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 2 | Unknown | 2 | 9 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 2 | Unknown | 3 | 9 | 9 | 9 | 0 | No | 174900 |
| $SO(2)$ | 2 | 2 | Unknown | 4 | 9 | 17 | 9 | 0 | No | 174900 |
| $SO(2)$ | 2 | 2 | Unknown | 5 | 9 | 29 | 9 | 0 | No | 174900 |
| $SO(2)$ | 2 | 2 | Known | 1 | 8 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 2 | Known | 2 | 8 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 2 | Known | 3 | 8 | 9 | 8 | 0 | No | 349800 |
| $SO(2)$ | 2 | 2 | Known | 4 | 8 | 17 | 8 | 0 | No | 349800 |
| $SO(2)$ | 2 | 2 | Known | 5 | 8 | 29 | 8 | 0 | No | 349800 |
| $SO(2)$ | 2 | 3 | Unknown | 1 | 14 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 3 | Unknown | 2 | 14 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 3 | Unknown | 3 | 14 | 9 | 9 | 0 | No | 296382 |
| $SO(2)$ | 2 | 3 | Unknown | 4 | 14 | 17 | 14 | 0 | No | 51725 |
| $SO(2)$ | 2 | 3 | Unknown | 5 | 14 | 29 | 14 | 0 | No | 51725 |
| $SO(2)$ | 2 | 3 | Known | 1 | 12 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 3 | Known | 2 | 12 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 3 | Known | 3 | 12 | 9 | 9 | 0 | No | 296382 |
| $SO(2)$ | 2 | 3 | Known | 4 | 12 | 17 | 12 | 0 | No | 390310 |
| $SO(2)$ | 2 | 3 | Known | 5 | 12 | 29 | 12 | 0 | No | 390310 |
| $SO(2)$ | 2 | 4 | Unknown | 1 | 19 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 4 | Unknown | 2 | 19 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 4 | Unknown | 3 | 19 | 9 | 9 | 0 | No | 296382 |
| $SO(2)$ | 2 | 4 | Unknown | 4 | 19 | 17 | 16 | 1 | No | 743865 |
| $SO(2)$ | 2 | 4 | Unknown | 5 | 19 | 29 | 19 | 0 | No | 715218 |
| $SO(2)$ | 2 | 4 | Known | 1 | 16 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 2 | 4 | Known | 2 | 16 | 4 | 4 | 0 | No | 999555 |
| $SO(2)$ | 2 | 4 | Known | 3 | 16 | 9 | 9 | 0 | No | 296382 |
| $SO(2)$ | 2 | 4 | Known | 4 | 16 | 17 | 16 | 0 | No | 743865 |
| $SO(2)$ | 2 | 4 | Known | 5 | 16 | 29 | 16 | 0 | No | 743865 |
| $O(2)$ | 3 | 2 | Unknown | 1 | 13 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 2 | Unknown | 2 | 13 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 2 | Unknown | 3 | 13 | 11 | 11 | 0 | No | 278293 |
| $O(2)$ | 3 | 2 | Unknown | 4 | 13 | 25 | 13 | 0 | No | 730587 |
| $O(2)$ | 3 | 2 | Unknown | 5 | 13 | 46 | 13 | 0 | No | 730587 |
| $O(2)$ | 3 | 2 | Known | 1 | 12 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 2 | Known | 2 | 12 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 2 | Known | 3 | 12 | 11 | 10 | 1 | No | 556586 |
| $O(2)$ | 3 | 2 | Known | 4 | 12 | 25 | 12 | 0 | No | 461171 |
| $O(2)$ | 3 | 2 | Known | 5 | 12 | 46 | 12 | 0 | No | 461171 |
| $O(2)$ | 3 | 3 | Unknown | 1 | 20 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 3 | Unknown | 2 | 20 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 3 | Unknown | 3 | 20 | 11 | 11 | 0 | No | 18518 |
| $O(2)$ | 3 | 3 | Unknown | 4 | 20 | 25 | 19 | 1 | Yes | 735395 |
| $O(2)$ | 3 | 3 | Unknown | 5 | 20 | 46 | 20 | 0 | No | 102036 |
| $O(2)$ | 3 | 3 | Known | 1 | 18 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 3 | Known | 2 | 18 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 3 | Known | 3 | 18 | 11 | 11 | 0 | No | 18518 |
| $O(2)$ | 3 | 3 | Known | 4 | 18 | 25 | 18 | 0 | No | 345577 |
| $O(2)$ | 3 | 3 | Known | 5 | 18 | 46 | 18 | 0 | No | 345577 |
| $O(2)$ | 3 | 4 | Unknown | 1 | 27 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 4 | Unknown | 2 | 27 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 4 | Unknown | 3 | 27 | 11 | 11 | 0 | No | 18518 |
| $O(2)$ | 3 | 4 | Unknown | 4 | 27 | 25 | 22 | 3 | No | 541214 |
| $O(2)$ | 3 | 4 | Unknown | 5 | 27 | 46 | 27 | 0 | No | 166035 |
| $O(2)$ | 3 | 4 | Known | 1 | 24 | 1 | 1 | 0 | No | 1 |
| $O(2)$ | 3 | 4 | Known | 2 | 24 | 5 | 5 | 0 | No | 771203 |
| $O(2)$ | 3 | 4 | Known | 3 | 24 | 11 | 11 | 0 | No | 18518 |
| $O(2)$ | 3 | 4 | Known | 4 | 24 | 25 | 22 | 2 | Yes | 541214 |
| $O(2)$ | 3 | 4 | Known | 5 | 24 | 46 | 24 | 0 | No | 301590 |
| $SO(2)$ | 3 | 2 | Unknown | 1 | 13 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 2 | Unknown | 2 | 13 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 2 | Unknown | 3 | 13 | 13 | 13 | 0 | No | 627626 |
| $SO(2)$ | 3 | 2 | Unknown | 4 | 13 | 31 | 13 | 0 | No | 627626 |
| $SO(2)$ | 3 | 2 | Unknown | 5 | 13 | 63 | 13 | 0 | No | 627626 |
| $SO(2)$ | 3 | 2 | Known | 1 | 12 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 2 | Known | 2 | 12 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 2 | Known | 3 | 12 | 13 | 12 | 0 | No | 255249 |
| $SO(2)$ | 3 | 2 | Known | 4 | 12 | 31 | 12 | 0 | No | 255249 |
| $SO(2)$ | 3 | 2 | Known | 5 | 12 | 63 | 12 | 0 | No | 255249 |
| $SO(2)$ | 3 | 3 | Unknown | 1 | 20 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 3 | Unknown | 2 | 20 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 3 | Unknown | 3 | 20 | 13 | 13 | 0 | No | 594470 |
| $SO(2)$ | 3 | 3 | Unknown | 4 | 20 | 31 | 20 | 0 | No | 660403 |
| $SO(2)$ | 3 | 3 | Unknown | 5 | 20 | 63 | 20 | 0 | No | 660403 |
| $SO(2)$ | 3 | 3 | Known | 1 | 18 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 3 | Known | 2 | 18 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 3 | Known | 3 | 18 | 13 | 13 | 0 | No | 594470 |
| $SO(2)$ | 3 | 3 | Known | 4 | 18 | 31 | 18 | 0 | No | 789041 |
| $SO(2)$ | 3 | 3 | Known | 5 | 18 | 63 | 18 | 0 | No | 789041 |
| $SO(2)$ | 3 | 4 | Unknown | 1 | 27 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 4 | Unknown | 2 | 27 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 4 | Unknown | 3 | 27 | 13 | 13 | 0 | No | 594470 |
| $SO(2)$ | 3 | 4 | Unknown | 4 | 27 | 31 | 27 | 0 | No | 287118 |
| $SO(2)$ | 3 | 4 | Unknown | 5 | 27 | 63 | 27 | 0 | No | 287118 |
| $SO(2)$ | 3 | 4 | Known | 1 | 24 | 1 | 1 | 0 | No | 1 |
| $SO(2)$ | 3 | 4 | Known | 2 | 24 | 5 | 5 | 0 | No | 771203 |
| $SO(2)$ | 3 | 4 | Known | 3 | 24 | 13 | 13 | 0 | No | 594470 |
| $SO(2)$ | 3 | 4 | Known | 4 | 24 | 31 | 24 | 0 | No | 151937 |
| $SO(2)$ | 3 | 4 | Known | 5 | 24 | 63 | 24 | 0 | No | 151937 |

### Appendix B. Full discrete groups (89 cases)

| Model | $L$ | $K$ | $d$ | $n$ | $N$ | $r$ | $\delta$ | Genuine defect | Minor modulo $p$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $D_L$ | 5 | 2 | 4 | 11 | 19 | 11 | 0 | No | 343368 |
| $D_L$ | 5 | 3 | 4 | 17 | 19 | 16 | 1 | Yes | 602853 |
| $D_L$ | 5 | 4 | 4 | 23 | 19 | 18 | 1 | No | 824878 |
| $D_L$ | 5 | 5 | 4 | 29 | 19 | 19 | 0 | No | 351382 |
| $D_L$ | 6 | 2 | 4 | 13 | 28 | 13 | 0 | No | 252912 |
| $D_L$ | 6 | 3 | 4 | 20 | 28 | 20 | 0 | No | 911035 |
| $D_L$ | 6 | 4 | 4 | 27 | 28 | 25 | 2 | Yes | 513523 |
| $D_L$ | 6 | 5 | 4 | 34 | 28 | 27 | 1 | No | 1376 |
| $D_L$ | 7 | 2 | 4 | 15 | 33 | 15 | 0 | No | 461997 |
| $D_L$ | 7 | 3 | 4 | 23 | 33 | 23 | 0 | No | 899948 |
| $D_L$ | 7 | 4 | 4 | 31 | 33 | 30 | 1 | Yes | 929476 |
| $D_L$ | 7 | 5 | 4 | 39 | 33 | 32 | 1 | No | 428594 |
| $D_L$ | 8 | 2 | 4 | 17 | 45 | 17 | 0 | No | 998575 |
| $D_L$ | 8 | 3 | 4 | 26 | 45 | 26 | 0 | No | 883907 |
| $D_L$ | 8 | 4 | 4 | 35 | 45 | 35 | 0 | No | 59332 |
| $D_L$ | 8 | 5 | 4 | 44 | 45 | 42 | 2 | Yes | 630070 |
| $D_L$ | 9 | 2 | 4 | 19 | 53 | 19 | 0 | No | 811384 |
| $D_L$ | 9 | 3 | 4 | 29 | 53 | 29 | 0 | No | 159968 |
| $D_L$ | 9 | 4 | 4 | 39 | 53 | 39 | 0 | No | 169622 |
| $D_L$ | 9 | 5 | 4 | 49 | 53 | 49 | 0 | No | 982619 |
| $D_L$ | 5 | 4 | 5 | 23 | 35 | 23 | 0 | No | 594424 |
| $D_L$ | 5 | 4 | 6 | 23 | 61 | 23 | 0 | No | 594424 |
| $C_L$ | 6 | 1 | 3 | 6 | 15 | 6 | 0 | No | 453961 |
| $C_L$ | 6 | 2 | 3 | 13 | 15 | 13 | 0 | No | 742043 |
| $C_L$ | 6 | 3 | 3 | 20 | 15 | 15 | 0 | No | 510787 |
| $D_L$ | 6 | 1 | 3 | 6 | 12 | 6 | 0 | No | 289085 |
| $D_L$ | 6 | 2 | 3 | 13 | 12 | 12 | 0 | No | 636788 |
| $C_L$ | 7 | 1 | 3 | 7 | 17 | 7 | 0 | No | 473494 |
| $C_L$ | 7 | 2 | 3 | 15 | 17 | 15 | 0 | No | 436223 |
| $C_L$ | 7 | 3 | 3 | 23 | 17 | 17 | 0 | No | 555170 |
| $D_L$ | 7 | 1 | 3 | 7 | 13 | 7 | 0 | No | 905700 |
| $D_L$ | 7 | 2 | 3 | 15 | 13 | 13 | 0 | No | 37555 |
| $C_L$ | 8 | 1 | 3 | 8 | 21 | 8 | 0 | No | 495176 |
| $C_L$ | 8 | 2 | 3 | 17 | 21 | 17 | 0 | No | 104787 |
| $C_L$ | 8 | 3 | 3 | 26 | 21 | 21 | 0 | No | 298783 |
| $D_L$ | 8 | 1 | 3 | 8 | 16 | 8 | 0 | No | 810649 |
| $D_L$ | 8 | 2 | 3 | 17 | 16 | 16 | 0 | No | 422788 |
| $C_L$ | 9 | 1 | 3 | 9 | 25 | 9 | 0 | No | 914549 |
| $C_L$ | 9 | 2 | 3 | 19 | 25 | 19 | 0 | No | 13466 |
| $C_L$ | 9 | 3 | 3 | 29 | 25 | 25 | 0 | No | 23369 |
| $D_L$ | 9 | 1 | 3 | 9 | 18 | 9 | 0 | No | 443184 |
| $D_L$ | 9 | 2 | 3 | 19 | 18 | 18 | 0 | No | 859239 |
| $C_L$ | 10 | 1 | 3 | 10 | 29 | 10 | 0 | No | 982311 |
| $C_L$ | 10 | 2 | 3 | 21 | 29 | 21 | 0 | No | 734539 |
| $C_L$ | 10 | 3 | 3 | 32 | 29 | 29 | 0 | No | 873831 |
| $D_L$ | 10 | 1 | 3 | 10 | 21 | 10 | 0 | No | 938100 |
| $D_L$ | 10 | 2 | 3 | 21 | 21 | 21 | 0 | No | 173494 |
| $D_L$ | 10 | 3 | 3 | 32 | 21 | 21 | 0 | No | 79006 |
| $C_L$ | 11 | 1 | 3 | 11 | 33 | 11 | 0 | No | 853005 |
| $C_L$ | 11 | 2 | 3 | 23 | 33 | 23 | 0 | No | 25276 |
| $C_L$ | 11 | 3 | 3 | 35 | 33 | 33 | 0 | No | 731772 |
| $D_L$ | 11 | 1 | 3 | 11 | 23 | 11 | 0 | No | 277745 |
| $D_L$ | 11 | 2 | 3 | 23 | 23 | 23 | 0 | No | 321356 |
| $D_L$ | 11 | 3 | 3 | 35 | 23 | 23 | 0 | No | 444894 |
| $C_L$ | 12 | 1 | 3 | 12 | 39 | 12 | 0 | No | 324486 |
| $C_L$ | 12 | 2 | 3 | 25 | 39 | 25 | 0 | No | 703302 |
| $C_L$ | 12 | 3 | 3 | 38 | 39 | 38 | 0 | No | 7332 |
| $C_L$ | 12 | 4 | 3 | 51 | 39 | 39 | 0 | No | 720399 |
| $D_L$ | 12 | 1 | 3 | 12 | 27 | 12 | 0 | No | 740274 |
| $D_L$ | 12 | 2 | 3 | 25 | 27 | 25 | 0 | No | 581910 |
| $D_L$ | 12 | 3 | 3 | 38 | 27 | 27 | 0 | No | 17035 |
| $C_L$ | 13 | 1 | 3 | 13 | 43 | 13 | 0 | No | 630887 |
| $C_L$ | 13 | 2 | 3 | 27 | 43 | 27 | 0 | No | 871431 |
| $C_L$ | 13 | 3 | 3 | 41 | 43 | 41 | 0 | No | 631916 |
| $C_L$ | 13 | 4 | 3 | 55 | 43 | 43 | 0 | No | 592980 |
| $D_L$ | 13 | 1 | 3 | 13 | 29 | 13 | 0 | No | 677230 |
| $D_L$ | 13 | 2 | 3 | 27 | 29 | 27 | 0 | No | 665785 |
| $D_L$ | 13 | 3 | 3 | 41 | 29 | 29 | 0 | No | 407924 |
| $C_L$ | 14 | 1 | 3 | 14 | 49 | 14 | 0 | No | 852792 |
| $C_L$ | 14 | 2 | 3 | 29 | 49 | 29 | 0 | No | 310267 |
| $C_L$ | 14 | 3 | 3 | 44 | 49 | 44 | 0 | No | 74725 |
| $C_L$ | 14 | 4 | 3 | 59 | 49 | 49 | 0 | No | 252620 |
| $D_L$ | 14 | 1 | 3 | 14 | 33 | 14 | 0 | No | 554733 |
| $D_L$ | 14 | 2 | 3 | 29 | 33 | 29 | 0 | No | 438135 |
| $D_L$ | 14 | 3 | 3 | 44 | 33 | 33 | 0 | No | 528666 |
| $C_L$ | 15 | 1 | 3 | 15 | 55 | 15 | 0 | No | 384180 |
| $C_L$ | 15 | 2 | 3 | 31 | 55 | 31 | 0 | No | 792493 |
| $C_L$ | 15 | 3 | 3 | 47 | 55 | 47 | 0 | No | 430580 |
| $C_L$ | 15 | 4 | 3 | 63 | 55 | 55 | 0 | No | 387487 |
| $D_L$ | 15 | 1 | 3 | 15 | 36 | 15 | 0 | No | 869124 |
| $D_L$ | 15 | 2 | 3 | 31 | 36 | 31 | 0 | No | 619614 |
| $D_L$ | 15 | 3 | 3 | 47 | 36 | 36 | 0 | No | 94745 |
| $C_L$ | 16 | 1 | 3 | 16 | 61 | 16 | 0 | No | 691295 |
| $C_L$ | 16 | 2 | 3 | 33 | 61 | 33 | 0 | No | 855370 |
| $C_L$ | 16 | 3 | 3 | 50 | 61 | 50 | 0 | No | 200069 |
| $C_L$ | 16 | 4 | 3 | 67 | 61 | 61 | 0 | No | 794048 |
| $D_L$ | 16 | 1 | 3 | 16 | 40 | 16 | 0 | No | 963500 |
| $D_L$ | 16 | 2 | 3 | 33 | 40 | 33 | 0 | No | 754590 |
| $D_L$ | 16 | 3 | 3 | 50 | 40 | 40 | 0 | No | 280537 |

### Appendix C. Folded pMRA (47 cases)

| Model | $L$ | $K$ | $d$ | $n$ | $N$ | $r$ | $\delta$ | Genuine defect | Minor modulo $p$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Odd-length pMRA | 5 | 2 | 3 | 11 | 8 | 8 | 0 | No | 411293 |
| Odd-length pMRA | 5 | 2 | 4 | 11 | 13 | 11 | 0 | No | 373214 |
| Odd-length pMRA | 5 | 3 | 3 | 17 | 8 | 8 | 0 | No | 411293 |
| Odd-length pMRA | 5 | 3 | 4 | 17 | 13 | 13 | 0 | No | 296668 |
| Odd-length pMRA | 5 | 4 | 3 | 23 | 8 | 8 | 0 | No | 411293 |
| Odd-length pMRA | 5 | 4 | 4 | 23 | 13 | 13 | 0 | No | 296668 |
| Even-length pMRA, observable quotient | 6 | 1 | 3 | 5 | 9 | 5 | 0 | No | 44884 |
| Even-length pMRA, observable quotient | 6 | 2 | 3 | 11 | 9 | 9 | 0 | No | 469752 |
| Odd-length pMRA | 7 | 1 | 3 | 7 | 13 | 7 | 0 | No | 358247 |
| Odd-length pMRA | 7 | 2 | 3 | 15 | 13 | 13 | 0 | No | 443980 |
| Odd-length pMRA | 7 | 2 | 4 | 15 | 28 | 15 | 0 | No | 627015 |
| Odd-length pMRA | 7 | 3 | 3 | 23 | 13 | 13 | 0 | No | 661594 |
| Odd-length pMRA | 7 | 3 | 4 | 23 | 28 | 23 | 0 | No | 78462 |
| Odd-length pMRA | 7 | 4 | 3 | 31 | 13 | 13 | 0 | No | 661594 |
| Odd-length pMRA | 7 | 4 | 4 | 31 | 28 | 28 | 0 | No | 946150 |
| Even-length pMRA, observable quotient | 8 | 1 | 3 | 7 | 12 | 7 | 0 | No | 385505 |
| Even-length pMRA, observable quotient | 8 | 2 | 3 | 15 | 12 | 12 | 0 | No | 388083 |
| Odd-length pMRA | 9 | 1 | 3 | 9 | 18 | 9 | 0 | No | 91541 |
| Odd-length pMRA | 9 | 2 | 3 | 19 | 18 | 18 | 0 | No | 532174 |
| Odd-length pMRA | 9 | 2 | 4 | 19 | 51 | 19 | 0 | No | 114839 |
| Odd-length pMRA | 9 | 3 | 3 | 29 | 18 | 18 | 0 | No | 176569 |
| Odd-length pMRA | 9 | 3 | 4 | 29 | 51 | 29 | 0 | No | 440107 |
| Odd-length pMRA | 9 | 4 | 3 | 39 | 18 | 18 | 0 | No | 176569 |
| Odd-length pMRA | 9 | 4 | 4 | 39 | 51 | 39 | 0 | No | 827217 |
| Even-length pMRA, observable quotient | 10 | 1 | 3 | 9 | 17 | 9 | 0 | No | 875752 |
| Even-length pMRA, observable quotient | 10 | 2 | 3 | 19 | 17 | 17 | 0 | No | 690446 |
| Odd-length pMRA | 11 | 1 | 3 | 11 | 23 | 11 | 0 | No | 348898 |
| Odd-length pMRA | 11 | 2 | 3 | 23 | 23 | 23 | 0 | No | 3707 |
| Odd-length pMRA | 11 | 2 | 4 | 23 | 79 | 23 | 0 | No | 3707 |
| Odd-length pMRA | 11 | 3 | 3 | 35 | 23 | 23 | 0 | No | 686153 |
| Odd-length pMRA | 11 | 3 | 4 | 35 | 79 | 35 | 0 | No | 622567 |
| Odd-length pMRA | 11 | 4 | 3 | 47 | 23 | 23 | 0 | No | 686153 |
| Odd-length pMRA | 11 | 4 | 4 | 47 | 79 | 47 | 0 | No | 513454 |
| Even-length pMRA, observable quotient | 12 | 1 | 3 | 11 | 22 | 11 | 0 | No | 472980 |
| Even-length pMRA, observable quotient | 12 | 2 | 3 | 23 | 22 | 22 | 0 | No | 970035 |
| Odd-length pMRA | 13 | 1 | 3 | 13 | 29 | 13 | 0 | No | 707924 |
| Odd-length pMRA | 13 | 2 | 3 | 27 | 29 | 27 | 0 | No | 974324 |
| Odd-length pMRA | 13 | 3 | 3 | 41 | 29 | 29 | 0 | No | 17782 |
| Even-length pMRA, observable quotient | 14 | 1 | 3 | 13 | 28 | 13 | 0 | No | 307382 |
| Even-length pMRA, observable quotient | 14 | 2 | 3 | 27 | 28 | 27 | 0 | No | 724108 |
| Even-length pMRA, observable quotient | 14 | 3 | 3 | 41 | 28 | 28 | 0 | No | 461786 |
| Odd-length pMRA | 15 | 1 | 3 | 15 | 36 | 15 | 0 | No | 26033 |
| Odd-length pMRA | 15 | 2 | 3 | 31 | 36 | 31 | 0 | No | 827648 |
| Odd-length pMRA | 15 | 3 | 3 | 47 | 36 | 36 | 0 | No | 76315 |
| Even-length pMRA, observable quotient | 16 | 1 | 3 | 15 | 34 | 15 | 0 | No | 999538 |
| Even-length pMRA, observable quotient | 16 | 2 | 3 | 31 | 34 | 31 | 0 | No | 401802 |
| Even-length pMRA, observable quotient | 16 | 3 | 3 | 47 | 34 | 34 | 0 | No | 98357 |

### Appendix D. The three scripts used in the exploration

The following listings reproduce the scripts used during the exploratory work verbatim. Section 8 gives the current scripts, data, and reproduction commands. The discrete script reuses the integer orbit-evaluation function from the original checkpoint. [Definition of evaluate_orbit](../scripts/check_generic_jacobian.py#L57)

<details><summary>scan_continuous.py</summary>

~~~python
"""Exact Jacobians for bandlimited SO(2)/O(2) mixtures on a rotation slice.

The coordinates in one row are (a0, positive real z1, Re z2, Im z2, ...).
Zero-total-frequency monomials and their conjugates give a real basis:
one real part per conjugate pair for O(2), plus its imaginary part for
SO(2) when the two monomials differ. Degree zero is excluded. CSV rows
and columns are zero based in the ordering generated here. Positive integer
witnesses, scaled integer minors, and analytic upper bounds certify all
ranks in characteristic zero. No finite-field rank alone is an upper bound.
"""
import argparse
import csv
from itertools import combinations_with_replacement
from math import prod, comb
from pathlib import Path
import random
import sympy as sp

PRIME = 1000003


def basis(m, group, degree, grid_length=None):
    modes = tuple(range(-m,m+1))
    result = []
    for d in range(1,degree+1):
        for powers in combinations_with_replacement(modes,d):
            total = sum(powers)
            if (total if grid_length is None else total % grid_length) != 0:
                continue
            opposite = tuple(-f for f in reversed(powers))
            if powers > opposite:
                continue
            result.append((powers,0))
            if group == 'SO2' and powers != opposite:
                result.append((powers,1))
    return result


def product(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def evaluate(moment, sample):
    powers, part = moment
    a, r, *pair_coordinates = sample
    z = [(a,0),(r,0)] + list(zip(pair_coordinates[::2],pair_coordinates[1::2]))
    terms = [(z[abs(f)][0], (1 if f>=0 else -1)*z[abs(f)][1]) for f in powers]
    def monomial(skip=None):
        value = (1,0)
        for idx,t in enumerate(terms):
            if idx != skip:
                value = product(value,t)
        return value
    value = monomial()[part]
    gradient = [0]*len(sample)
    for i,f in enumerate(powers):
        deriv = monomial(i)
        j = abs(f) if abs(f)<2 else 2*abs(f)-2
        gradient[j] += deriv[part]
        if abs(f)>=2:
            gradient[j+1] += product(deriv,(0,1 if f>0 else -1))[part]
    return value, gradient


def jacobian(labels, samples, known):
    k = len(samples)
    rows = []
    for moment in labels:
        vals, grads = zip(*(evaluate(moment, sample) for sample in samples))
        # Positive integer weights 1,2,...,K, normalized by W=K(K+1)/2.
        # Multiply all signal columns by W; weight columns use independent w1..w(K-1).
        row = [v*(i+1) for i,grad in enumerate(grads) for v in grad]
        if not known:
            row += [v-vals[-1] for v in vals[:-1]]
        rows.append(row)
    return rows


def pivots(rows):
    cache, out = {}, []
    for i, row in enumerate(rows):
        v = [x % PRIME for x in row]
        for j in sorted(cache):
            z = v[j]
            if z:
                v = [(a-z*b)%PRIME for a,b in zip(v,cache[j])]
        if not any(v):
            continue
        j = next(j for j,x in enumerate(v) if x)
        inv = pow(v[j],-1,PRIME)
        cache[j] = [x*inv % PRIME for x in v]
        out.append(i)
    return out, sorted(cache)


def samples_for(m,k):
    rng = random.Random(190291+m)
    return [tuple([512+i, rng.randrange(1,30)] + [rng.randrange(1,30) for _ in range(2*m-2)]) for i in range(k)]


def structural_bound(m, k, d, known, n, p):
    # All homogeneous powers P_i=|z_i|² are algebraically independent with s.
    # Leading K columns among (1,s,s²,P1,...,PM) are generically independent
    # for K>=3 up to its width. Schur solves for the trailing P_i P_j entries.
    # No product eliminated this way is a pure DC moment.
    missing = max(0, m+3-k)
    gram = comb(missing+1, 2) if d>=4 and k>=3 else 0
    dc = max(0, d-k) if known else 0
    return min(p,n-gram-dc)


def verify_left_normals(m, k, d, labels, jmat, samples, known, rank):
    """Independent exact classification of *all* left normals at genuine cells.

    The normals are zero on every moment coordinate containing phase. Each
    Gram normal is the differential of a (bordered) determinantal relation,
    up to a nonzero leading determinant. DC normals at fixed weights come
    from moment-map differentiation; elimination gives algebraic relations.
    """
    lookup = {label:i for i,label in enumerate(labels)}
    normals = []
    if d>=4 and k>=3:
        v = [(), (0,), (0,0)] + [(-i,i) for i in range(1,m+1)]
        values = sp.Matrix([[evaluate((modes,0), x)[0] if modes else 1
                             for modes in v] for x in samples])
        assert values.rank() == min(k,len(v))
        kernel = values.nullspace()
        for j,left in enumerate(kernel):
            for right in kernel[j:]:
                a = [0]*len(labels)
                for i,wm in enumerate(v):
                    for l,wn in enumerate(v):
                        freq = tuple(sorted(wm+wn))
                        if freq:
                            a[lookup[freq,0]] += left[i]*right[l]
                normals.append(a)
    if known and d>k:
        z = sp.Symbol('z')
        ann = prod(z - sample[0] for sample in samples)
        for e in range(d-k):
            primitive = sp.Poly(sp.integrate(z**e*ann,z),z)
            a = [0]*len(labels)
            for (deg,),coeff in primitive.terms():
                if deg:
                    a[lookup[(0,)*deg,0]] = coeff
            normals.append(a)
    assert normals
    normals = sp.Matrix(normals)
    assert normals*jmat == sp.zeros(normals.rows,jmat.cols)
    assert normals.rank() == len(labels)-rank
    return f"phase_free:{normals.rank()}"


def scan():
    result=[]
    for m in (2,3):
        for group in ('O2','SO2'):
            labels = basis(m, group, 5)
            # Sampling more than 5M points introduces no aliases to this order.
            assert basis(m, group, 5, grid_length=5*m+1) == labels
            for k in (2,3,4):
                for known in (False,True):
                    samples=samples_for(m,k)
                    rows=jacobian(labels,samples,known)
                    for d in range(1,6):
                        n = sum(len(modes)<=d for modes,_ in labels)
                        rr,cc = pivots(rows[:n])
                        r = len(rr)
                        p = len(rows[0])
                        bound = structural_bound(m,k,d,known,n,p)
                        assert r == bound
                        # Compute the integer minor in characteristic zero before reduction.
                        jmat = sp.Matrix(rows[:n])
                        residue = int(jmat.extract(rr,cc).to_DM().det())%PRIME
                        assert residue
                        genuine = (n>=p and r<p)
                        left = ''
                        if genuine:
                            left = verify_left_normals(m,k,d,labels[:n],jmat,samples,known,r)
                        result.append(dict(model=group,M=m,K=k,
                            weights='known' if known else 'unknown',d=d,
                            N_param_raw=p+k,N_param=p,N_inv=n,generic_rank=r,
                            defect=min(n,p)-r,genuine=int(genuine),
                            minor_mod_1000003=residue,
                            rows=' '.join(map(str,rr)),columns=' '.join(map(str,cc)),
                            left_kernel_genuine=left))
    return result


def phase_free_quartic_rank(m, k, known):
    # Coordinates generated by s, P1,...,Pm with weighted degrees 1,2,...,2.
    n = 4 + 3*m + comb(m+1,2)
    missing = max(0,m+3-k)
    loss = comb(missing+1,2)
    if known:
        loss += min(4,2*k-1) - min(4,k)
    return n-loss


def verify_all_k_formula():
    # Fixed K rank checks; the proof of the unbounded formula is in the report.
    for m in (2,3):
        labels = basis(m,'O2',4)
        pf_labels = [(f,p) for f,p in labels if f == tuple(-a for a in reversed(f))]
        for k in range(1,9):
            samples = samples_for(m,k)
            for known in (False,True):
                expected = phase_free_quartic_rank(m,k,known)
                pf_rows = jacobian(pf_labels,samples,known)
                assert len(pivots(pf_rows)[0]) == expected
                if m == 2:
                    full = jacobian(labels,samples,known)
                    assert len(pivots(full)[0]) == expected + min(2,k)


def verify_generic_fiber_coordinates():
    # Complete symbolic two-parameter fiber through the K=3, M=2 witness.
    x, u, v = sp.symbols('x u v')
    samples = samples_for(2,3)
    weights = [sp.Rational(i,6) for i in (1,2,3)]
    functional = lambda h: sum(w*h.subs(x,s[0]) for w,s in zip(weights,samples))
    mus = [functional(x**i) for i in range(5)]
    c0,c1 = sp.Matrix([[mus[0], mus[1]], [mus[1], mus[2]]]).inv()*sp.Matrix([-mus[2],-mus[3]])
    tangent = x**2+c1*x+c0
    original_f = prod(x-s[0] for s in samples)
    cubic = original_f+u*tangent
    powers = [sp.interpolate([(s[0],s[1]**2) for s in samples],x),
              sp.interpolate([(s[0],s[2]**2+s[3]**2) for s in samples],x)]
    phase = sp.interpolate([(s[0],s[1]**2*s[2]) for s in samples],x)
    phase_new = phase+v*tangent
    def new_value(h):
        remainder = sp.Poly(sp.rem(h,cubic,x),x)
        return sum(mus[i]*remainder.nth(i) for i in range(3))
    pf_features = ([x**d for d in range(5)]
                   + [x**j*p for p in powers for j in range(3)]
                   + [p*q for i,p in enumerate(powers) for q in powers[i:]])
    for h in pf_features:
        assert sp.expand(new_value(h)-functional(h)) == 0
    for j in range(2):
        assert sp.expand(new_value(x**j*phase_new)-functional(x**j*phase)) == 0
    # These two invisible coordinates recover u and v at full rank on this chart.
    assert sp.Poly(cubic,x).nth(2) == sp.Poly(original_f,x).nth(2) + u
    assert sp.Poly(phase_new,x).nth(2) == sp.Poly(phase,x).nth(2) + v


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=Path(__file__).with_name('continuous_results.csv'))
    args = parser.parse_args()
    verify_all_k_formula()
    verify_generic_fiber_coordinates()
    data = scan()
    with args.output.open('w',newline='') as out:
        writer = csv.DictWriter(out,fieldnames=data[0].keys(),lineterminator='\n')
        writer.writeheader()
        writer.writerows(data)
    for row in data:
        if row['genuine']:
            print(*(row[key] for key in ('model','M','K','weights','d','N_inv',
                                         'N_param','generic_rank','left_kernel_genuine')))
    print(f'{len(data)} rank bounds and nonzero integer minors certified.')
~~~

</details>

<details><summary>scan_discrete.py</summary>

~~~python
"""Exact Jacobian grid for cyclic/dihedral MRA (all mixture weights unknown)."""
import argparse
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import random

import numpy as np
import sympy as sp

from check_generic_jacobian import evaluate_orbit

PRIME = 1_000_003
OUTPUT = Path(__file__).with_name("discrete_results.csv")


@lru_cache(maxsize=None)
def orbit_basis(group, length, degree):
    result, seen = [], set()
    signs = (1,) if group == "C" else (1, -1)
    for indices in combinations_with_replacement(range(length), degree):
        if indices in seen:
            continue
        orbit = {tuple(sorted((s*i+a) % length for i in indices))
                 for s in signs for a in range(length)}
        result.append(sorted(orbit))
        seen.update(orbit)
    return result


@lru_cache(maxsize=None)
def sample_signal(length, component):
    # Same positive integer witness for every K and degree at a given length.
    rng = random.Random(415_099 + 10_001 * length + component)
    return [rng.randrange(1, 1000) for _ in range(length)]


@lru_cache(maxsize=None)
def signal_data(group, length, degree, component):
    signal = sample_signal(length, component)
    return [evaluate_orbit(orbit, signal) for orbit in orbit_basis(group, length, degree)]


def jacobian(group, length, k, d):
    rows = []
    for degree in range(1, d+1):
        blocks = [signal_data(group, length, degree, j) for j in range(k)]
        for value_gradients in zip(*blocks):
            values, gradients = zip(*value_gradients)
            # Divide every signal column by its nonzero weight. E.g. w_j=1/K.
            rows.append([g % PRIME for gradient in gradients for g in gradient]
                        + [(v - values[-1]) % PRIME for v in values[:-1]])
    return np.asarray(rows, dtype=np.int64)


def modular_minor(array):
    """Return a nonzero integer minor modulo PRIME, in the pivot order given."""
    a = array.copy() % PRIME
    row_names = np.arange(len(a))
    cols = []
    det = 1
    for col in range(a.shape[1]):
        j = len(cols)
        pivots = np.flatnonzero(a[j:, col])
        if not len(pivots):
            continue
        pivot = j + pivots[0]
        a[[j, pivot]] = a[[pivot, j]]
        row_names[[j, pivot]] = row_names[[pivot, j]]
        x = int(a[j, col])
        det = det * x % PRIME
        factors = a[j+1:, col] * pow(x, -1, PRIME) % PRIME
        a[j+1:, col:] = (a[j+1:, col:] - factors[:, None] * a[j, col:]) % PRIME
        cols.append(col)
    return list(map(int, row_names[:len(cols)])), cols, det


def power_gram_count(length, k):
    remaining = max(0, length//2 + 3 - k)
    return remaining*(remaining+1)//2


def polynomial_product(left, right):
    result = Counter()
    for x, a in left.items():
        for y, b in right.items():
            result[tuple(sorted(x+y))] += a*b
    return result


def verify_left_kernel(group, length, k, jac):
    """Differentiate the complete set of independent phase-free Schur borders."""
    s = Counter({(i,): 1 for i in range(length)})
    features = [Counter({(): 1}), s, polynomial_product(s, s)]
    for lag in range(length//2):
        features.append(Counter(tuple(sorted((i,(i+lag) % length))) for i in range(length)))
    reps = [orbit[0] for d in range(1,5) for orbit in orbit_basis(group,length,d)]
    # Product of invariants has constant monomial coefficient on each orbit.
    # Thus the coefficient at one representative is its orbit-sum coefficient.
    gram_coeffs = np.array([[[poly[rep] for rep in [(),*reps]]
                             for right in features
                             for poly in [polynomial_product(left,right)]]
                            for left in features], dtype=np.int64)
    mixed = []
    for d in range(1,5):
        values = [[f for f,_ in signal_data(group,length,d,j)] for j in range(k)]
        mixed.extend((np.array(values,dtype=np.int64).sum(axis=0) % PRIME)
                     * pow(k,-1,PRIME) % PRIME)
    gram = gram_coeffs @ np.array([1,*mixed],dtype=np.int64) % PRIME
    h_inv = np.array(sp.Matrix(gram[:k,:k]).inv_mod(PRIME).tolist(), dtype=np.int64)
    remaining = len(features)-k
    null = np.vstack([-(h_inv @ gram[:k,k:]) % PRIME, np.eye(remaining,dtype=np.int64)])
    assert not np.any(gram @ null % PRIME)
    gradients = []
    for i in range(remaining):
        for j in range(i,remaining):
            # In the reduced update z_i^T dG z_j, z=( -H^-1 B ; I ).
            # Constants have zero derivative. Reduce between matrix products.
            pair = np.outer(null[:,i],null[:,j]) % PRIME
            gradients.append((pair.ravel() @ gram_coeffs.reshape(len(pair)**2,-1))[1:] % PRIME)
    normals = np.array(gradients)
    assert not np.any(normals @ jac % PRIME)
    assert len(modular_minor(normals)[0]) == len(gradients)
    return len(gradients)


def verify_quartic_classification():
    """Classify all L>=5 where the quadratic Gram forces a genuine defect."""
    # For 2<=K<=m+2, n+g(K) increases with K and max(n+g)=(m+2)(L+1).
    # At L>=23 the number of quartic orbit-sums alone exceeds this:
    # binom(L+3,4)/(2L) >= (L+4)(L+1)/2,
    # equivalent to L^2-19L-90>=0, increasing from L=23 onwards.
    assert 23**2-19*23-90 >= 0
    forced = set()
    for length in range(5,23):
        n_inv = sum(len(orbit_basis("D",length,d)) for d in range(1,5))
        for k in range(2,length//2+3):
            n = (length+1)*k-1
            if n_inv >= n > n_inv-power_gram_count(length,k):
                forced.add((length,k))
    assert forced == {(5,3), (6,4), (7,4), (8,5)}
    return sorted(forced)


def verify_bandlimited_transfer():
    """Sampling at L>d*M preserves every zero-weight monomial through degree d."""
    m, d = 3, 4
    tuples = [word for degree in range(1,d+1) for word in
              combinations_with_replacement(range(-m,m+1),degree)]
    haar = {word for word in tuples if sum(word) == 0}
    assert len(haar) == 31
    assert len({min(word, tuple(-j for j in reversed(word))) for word in haar}) == 25
    for length in (13,14,17,32):
        assert {word for word in tuples if sum(word) % length == 0} == haar
    # The strict inequality is necessary; the degree-four all-3 monomial aliases at L=12.
    assert sum([3]*4) % 12 == 0


def check_sixth_order_phase_border():
    """At (D5,K4) a phase-bearing degree-six border coexists with full column rank."""
    features = []
    for i in range(4):
        signal = sample_signal(5,i)
        s = sum(signal)
        # F=sum x_j^3 contains Re(z1^2 conj(z2)) in the Fourier basis.
        # F^2 therefore contains a nonzero doubled phase character.
        f = sum(v**3 for v in signal)
        features.append([1,s,s*s,s**3,f])
    v = sp.Matrix(features)
    gram = v.T*v / 4
    h = gram[:4,:4]
    border = gram[:4,4]
    assert h.det() != 0 and gram.det() == 0
    assert h.det()*gram[4,4] == (border.T*h.adjugate()*border)[0]


def scan(group, length, k, d):
    a = jacobian(group, length, k, d)
    row, col, minor = modular_minor(a)
    upper = min(a.shape)
    # The leading K Gram block is invertible generically (see the report).
    gram_relations = 0
    if d == 4 and k >= 2:
        gram_relations = power_gram_count(length,k)
        upper = min(upper, len(a)-gram_relations)
    assert len(col) == upper, (group,length,k,d,len(col),upper)
    genuine = len(a) >= a.shape[1] and len(col) < a.shape[1]
    if genuine:
        assert d == 4 and verify_left_kernel(group,length,k,a) == len(a)-len(col)
    return dict(model=group, L=length, K=k, d=d, N_param=a.shape[1],
                N_inv=len(a), generic_rank=len(col), upper=upper,
                defect=min(a.shape)-len(col), genuine=int(genuine),
                gram_relations_4=gram_relations, minor_mod_1000003=minor,
                rows=" ".join(map(str, row)), columns=" ".join(map(str,col)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    results = [scan("D", l, k, 4) for l in range(5,10) for k in range(2,6)]
    results += [scan("D",5,4,d) for d in (5,6)]
    for l in range(6,17):
        for group in ("C","D"):
            n = sum(len(orbit_basis(group,l,d)) for d in (1,2,3))
            for k in range(1, (n+1)//(l+1)+2):
                results.append(scan(group,l,k,3))
    verify_bandlimited_transfer()
    check_sixth_order_phase_border()
    with args.output.open("w",newline="") as out:
        writer = csv.DictWriter(out, fieldnames=results[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    print("Gram-forced genuine quartic cases, all L>=5,K>=2:", verify_quartic_classification())
    print("rows", len(results))
    for v in results:
        if v["upper"] != v["generic_rank"] or v["defect"]:
            print(*(v[k] for k in ("model","L","K","d","N_inv","N_param","generic_rank","upper","defect")))


if __name__ == "__main__":
    main()
~~~

</details>

<details><summary>scan_projected.py</summary>

~~~python
"""Exact Jacobian scans for rotating before the odd/even reflection folds.

Python 3, SymPy and NumPy. Run: python -B scan_projected.py
Linear dimensions are characteristic-zero ranks of polynomial coefficient maps.
Lower bounds are nonzero Jacobian minors modulo 1000003, valid over Q.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod
import argparse
import csv
import random
from pathlib import Path

import numpy as np
import sympy as sp


PRIME = 1000003
OUT = Path(__file__).with_name("projected_results.csv")


def folds(n):
    if n % 2:
        return [(j, (-j) % n) for j in range(1, n // 2 + 1)]
    return [(j, (-1-j) % n) for j in range(n // 2)]


@lru_cache(None)
def cyclic_type(n, indices):
    # Every translated representative with zero as an index is considered.
    return min(tuple(sorted((x-i) % n for x in indices)) for i in indices)


@lru_cache(None)
def degree_map(n, d):
    pairs = folds(n)
    multi = list(combinations_with_replacement(range(len(pairs)), d))
    rows = []
    for inds in multi:
        row = Counter(cyclic_type(n, tuple(sorted(indices)))
                      for indices in product(*(pairs[j] for j in inds)))
        rows.append(row)
    columns = sorted(set().union(*(r.keys() for r in rows)))
    # Orbit stabilizers and the common 1/n multiply columns by nonzero
    # constants and do not change row dependence.
    coeff = sp.Matrix([[row[c] for c in columns] for row in rows])
    pivots = coeff.T.to_DM().rref()[1]
    return tuple(multi[i] for i in pivots)


def values_and_grad(n, multi, row):
    pairs = folds(n)
    images = [[row[(a-s)%n] + row[(b-s)%n] for a, b in pairs] for s in range(n)]
    evaluated, derivatives = [], []
    for inds in multi:
        value = 0
        grad = [0]*n
        for s, img in enumerate(images):
            term = prod(img[j] for j in inds)
            value += term
            for j in inds:
                left, right = pairs[j]
                derivative = term // img[j]
                grad[(left-s) % n] += derivative
                grad[(right-s) % n] += derivative
        # Even fold has exact common null mode, of alternating sign.
        if not n % 2:
            assert sum(grad[::2]) == sum(grad[1::2])
        evaluated.append(value)
        derivatives.append(grad[:n if n % 2 else n-1])
    return np.asarray(evaluated, dtype=np.int64), np.asarray(derivatives, dtype=np.int64)


def pivots_mod(matrix):
    rows = matrix.copy() % PRIME
    ids = list(range(len(rows)))
    chosen, columns = [], []
    for col in range(rows.shape[1]):
        lead = len(chosen)
        found = np.flatnonzero(rows[lead:, col])
        if not len(found):
            continue
        pivot = lead + int(found[0])
        rows[[lead, pivot]] = rows[[pivot, lead]]
        ids[lead], ids[pivot] = ids[pivot], ids[lead]
        inv = pow(int(rows[lead,col]), -1, PRIME)
        rows[lead] = (rows[lead] * inv) % PRIME
        rows[lead+1:] = (rows[lead+1:] - rows[lead+1:, col, None]*rows[lead]) % PRIME
        chosen.append(ids[lead]); columns.append(col)
    return chosen, columns


def det_mod(matrix):
    arr = matrix.copy() % PRIME
    value = 1
    for col in range(len(arr)):
        hits = np.flatnonzero(arr[col:,col])
        if not len(hits):
            return 0
        pivot = col + int(hits[0])
        if pivot != col:
            arr[[pivot, col]] = arr[[col, pivot]]
            value = -value
        p = int(arr[col, col])
        value = value*p % PRIME
        multipliers = (arr[col+1:,col]*pow(p, -1, PRIME)) % PRIME
        arr[col+1:] = (arr[col+1:] - multipliers[:,None]*arr[col]) % PRIME
    return value % PRIME


def scan(n, k, d):
    multis = [m for degree in range(1, d+1) for m in degree_map(n, degree)]
    rng = random.Random(280000+n)
    points = [[rng.randrange(1,50) for _ in range(n)] for _ in range(k)]
    vals, grads = zip(*(values_and_grad(n, multis, x) for x in points))
    jac = np.column_stack([*grads, *(v-vals[-1] for v in vals[:-1])])
    # The true normalized Jacobian additionally has row factors 1/L and
    # signal-column factors w_i. Take positive w_i=i/sum(1..K); all scales
    # are nonzero modulo PRIME. Last signal column per even component can
    # be dropped, since grad annihilates its alternating Nyquist vector.
    row_ids, col_ids = pivots_mod(jac)
    rank = len(row_ids)
    determinant = det_mod(jac[np.ix_(row_ids, col_ids)])
    assert determinant != 0 and rank == min(jac.shape)
    return dict(model="pMRA_odd" if n%2 else "pMRA_even_quotient",
                L=n, K=k, d=d, N_param=jac.shape[1], N_inv=len(multis), generic_rank=rank,
                defect=min(jac.shape)-rank, genuine=int(len(multis) >= jac.shape[1] > rank),
                N_param_raw=k*n+k-1, minor_mod_1000003=determinant,
                rows=" ".join(map(str,row_ids)), columns=" ".join(map(str,col_ids)))


def absolute_frequency(k, n):
    t = k % n
    return min(t, n-t)


def signed_sums(indices, n):
    return {absolute_frequency(sum(sign*k for k, sign in zip(indices, signs)), n)
            for signs in product((1,-1), repeat=len(indices))}


def check_cubic_projection(n):
    """All invariant tensors on the Nyquist-visible coordinates, or full odd D_n.

    Each zero-sum triple has a unique signed multiset up to overall negation
    once its absolute indices are known. For odd n>=7 the missing central
    test coordinate imposes u0=-2*sum(ui); the nonresonant i,i,j entries
    and (1,1,1) recover the coefficients of the monomials involving u0.
    """
    visible = [k for k in range(n) if n % 2 or k != n//2]
    for degree in range(1,4):
        types = {}
        for multiset in combinations_with_replacement(visible, degree):
            if sum(multiset) % n:
                continue
            absolute = tuple(sorted(absolute_frequency(k,n) for k in multiset))
            signed = min(multiset, tuple(sorted(-k % n for k in multiset)))
            assert types.setdefault(absolute, signed) == signed
        if n % 2 and degree == 3 and n >= 7:
            for i in range(1,n//2+1):
                assert any(j != i and (min(i,j), i, max(i,j)) not in types
                           for j in range(1,n//2+1))
            assert (1,1,1) not in types
        expected_loss = int(n == 5 and degree == 3)
        assert len(types)-len(degree_map(n,degree)) == expected_loss


def quartic_dc_equations(n):
    """Rows absent from the all-positive resonant quartic support.

    In order of increasing number of positive indices, columns multiply
    S^4, S^2 u_i^2, or S*u_{i}u_{j}u_{k}, with S=sum(ui). The factors
    -2 in the eliminated coordinate u0=-2S are invertible column scales.
    The resonant pure quartic coefficients can then be read off one by one.
    """
    frequencies = range(1,n//2+1)
    missing = [t for t in combinations_with_replacement(frequencies,4)
               if 0 not in signed_sums(t,n)]
    columns = [((),4)] + [((i,i),2) for i in frequencies]
    columns += [(t,1) for t in combinations_with_replacement(frequencies,3)
                if 0 in signed_sums(t,n)]
    indices = {term:index for index,term in enumerate(missing)}
    matrix = np.zeros((len(missing),len(columns)),dtype=np.int64)
    for j,(part,degree) in enumerate(columns):
        for more in product(frequencies,repeat=degree):
            row = indices.get(tuple(sorted(part+more)))
            if row is not None:
                matrix[row,j] += 1
    return matrix


def verify_projection_theorems():
    for n in range(5,17):
        check_cubic_projection(n)
    # These are the finite cases below the elementary large-q proof in the
    # report. At 5,7,9 verify the actual deficiency also from exact Q ranks.
    for n in range(5,27,2):
        matrix = quartic_dc_equations(n)
        rows, cols = pivots_mod(matrix)
        nullity = matrix.shape[1]-len(cols)
        assert nullity == {5:5, 7:5, 9:2}.get(n,0)
        if nullity:
            assert sp.Matrix(matrix.shape[0], matrix.shape[1],
                             matrix.ravel().tolist()).to_DM().rank() == len(cols)
        det = det_mod(matrix[np.ix_(rows,cols)])
        assert det != 0
        print(f"Odd L={n}, fourth-order projection kernel={nullity}, "
              f"reduced coefficient minor={det} mod {PRIME}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write computed CSV; default is verify")
    args = parser.parse_args()
    verify_projection_theorems()
    cases = {(n,k,d) for n in (5,7,9,11) for k in (2,3,4) for d in (3,4)}
    for n in range(6,17):
        dim = sum(len(degree_map(n, j)) for j in (1,2,3))
        num_signal = n if n%2 else n-1
        for k in range(1,(dim+1)//(num_signal+1)+2):
            cases.add((n,k,3))
    result = [scan(*case) for case in sorted(cases)]
    for row in result:
        print(row['L'],row['K'],row['d'],row['N_param'],row['N_inv'],row['generic_rank'],row['defect'])
    if args.write:
        with OUT.open('w', newline='') as f:
            writer = csv.DictWriter(f,fieldnames=result[0].keys(), lineterminator='\n')
            writer.writeheader(); writer.writerows(result)
    else:
        with OUT.open(newline='') as f:
            assert list(csv.DictReader(f)) == [{k:str(v) for k,v in row.items()} for row in result]


if __name__ == "__main__":
    main()
~~~

</details>
