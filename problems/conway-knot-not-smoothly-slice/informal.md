# The Conway knot is not slice

**Lisa Piccirillo**

*Source:* [arXiv:1808.02923](https://arxiv.org/abs/1808.02923) [math.GT], 8 Aug 2018; published in *Annals of Mathematics* **191** (2020), no. 2, 581–591. Converted from the author's LaTeX source to Markdown with LaTeX math.

## Abstract

A knot is said to be slice if it bounds a smooth properly embedded disk in $B^4$. We demonstrate that the Conway knot, $11n34$ in the Rolfsen tables, is not slice. This completes the classification of slice knots under 13 crossings, and gives the first example of a non-slice knot which is both topologically slice and a positive mutant of a slice knot.

---

## 1. Introduction

The classical study of knots in $S^3$ is 3-dimensional; a knot is defined to be trivial if it bounds an embedded disk in $S^3$. Concordance, first defined by Fox in [Fox62], is a 4-dimensional extension; a knot in $S^3$ is trivial in concordance if it bounds an embedded disk in $B^4$. In four dimensions one has to take care about what sort of disks are permitted. A knot is slice if it bounds a smoothly embedded disk in $B^4$, and topologically slice if it bounds a locally flat disk in $B^4$. There are many slice knots which are not the unknot, and many topologically slice knots which are not slice. 

It is natural to ask how characteristics of 3-dimensional knotting interact with concordance and questions of this sort are prevalent in the literature. Modifying a knot by positive mutation is particularly difficult to detect in concordance; we define positive mutation now. 

A Conway sphere for an oriented knot $K$ is an embedded $S^2$ in $S^3$ that meets the knot transversely in four points. The Conway sphere splits $S^3$ into two 3-balls, $B_1$ and $B_2$, and $K$ into two tangles $K_{B_1}$ and $K_{B_2}$. Any knot $K^*$  obtained from $K_{B_1}$ and $K_{B_2}$ after regluing $B_1$ to $B_2$ via an involution of the Conway sphere is called a mutant of $K$. If $K^*$ inherits a well-defined orientation from that of $K_{B_1}$ and $K_{B_2}$ then $K^*$ is a positive mutant of $K$. See Figure 1 for an example.

Positive mutation preserves many three dimensional invariants of a knot, including the Alexander, Jones, Homfly, and Kauffman polynomials [MT90], the S-equivalence class [KL01], hyperbolic volume [Rub87], and 2-fold branched cover. Other powerful invariants are conjectured to be preserved by mutation, such as Khovanov homology [BN05] and the $\delta$-graded knot Floer groups [BL12]. Studying the sliceness of knots which arise as a positive mutant of a slice knot is even trickier: all abelian and all but the subtlest metabelian sliceness obstructions vanish for such a knot, Rasmussen's s-invariant is conjectured to vanish [BN02], and it is unknown whether any Heegaard Floer sliceness obstructions can detect such a knot. 

![conwayandKT](figures/pic20_conwayandKT.png)

*Figure 1: Positive mutation from the Conway knot $C$ to the Kinoshita-Teresaka knot*

The smallest pair of positive mutant knots, the 11 crossing Conway knot $C$ and Kinoshita-Teresaka knot, were discovered by Conway in [Con70]; see Figure 1. These knots are also the smallest nontrivial knots with Alexander polynomial 1, hence all of their abelian and metabelian sliceness obstrucitons vanish, and by Freedman [Fre83] both knots are topologically slice. The Conway and Kinoshita-Teresaka knots were first distinguished in isotopy by Riley in [Ril71] via carefull study of their groups and later their Seifert genera were distinguished by Gabai [Gab]. One can readily show that the Kinoshita-Teresaka knot is slice. Despite the wealth of sliceness obstructions constructed in the past 20 years which are not known to be mutation invariant and do not necessarily vanish for Alexander polynomial 1 knots, it has remained open whether the Conway knot is slice. 

In 2001 Kirk and Livingston gave the first examples of non slice knots which are positive mutants of slice knots [KL01], and other examples have appeared since [KL05, HKL10, Mil17]. All of these works rely on careful analysis of metabelian sliceness obstructions. Since metabelian obstructions obstruct topological sliceness, these techniques cannot detect any topologically slice knot which is a mutant of a slice knot, and are especially poorly suited to an Alexander polynomial 1 knot such as the Conway knot. 

**Theorem 1.1**. The Conway knot is not slice

This completes the classification of slice knots of under 13 crossings [CL05] and gives the first example of a non-slice knot which is both a positive mutant of a slice knot and topologically slice. 

Since there are no sliceness obstructions known to be well suited to detecting the Conway knot, we abandon the Conway knot. We will instead construct a knot $K'$ such that the Conway knot is slice if and only if $K'$ is slice, and concern ourselves with detecting the sliceness of this $K'$. (Experts will note that our $K'$ is not concordant to the Conway knot.) To construct such a $K'$ we will be interested in the following manifold. 

**Definition 1.2**. A knot trace $X(K)$ is a four manifold obtained by attaching a 0-framed 2-handle to $B^4$ with attaching sphere $K$.

We will use $\cong$ to denote diffeomorphisms of manifolds. The following observation is folklore, for an early use see [KM78].

**Lemma 1.3**. $K$ is slice if and only if $X(K)$ smoothly embeds in $S^4$.

*Proof.* For the `only if' direction: Consider $S^4$ and a smooth $S^3$ therein which decomposes $S^4$ into the union of two 4-balls $B_1$ and $B_2$. Consider $K$ sitting in this $S^3$. Since $K$ is slice, we can find a smoothly embedded disk $D_K$ which $K$ bounds in $B_1$. Observe now that $B_2\cup \overline{ \nu (D_K)} \cong X(K)$ is smoothly embedded in $S^4$. 

For the `if' direction: Let $F:S^2\to X(K)$ be a piecewise linear embedding such that the image of $F$ consists of the union of the cone on $K$ with the core of the two handle. Notice that $F$ is smooth away from the cone point $p$. Let $i:X(K)\to S^4$ be a smooth embedding. Then $(i\circ F)$ is a piecewise linear embedding of $S^2$ in $S^4$, which is smooth away from $i(p)$. Note that $W:=S^4\smallsetminus\nu(i(p))\cong B^4$ and that the restriction of $(i \circ F)$ to the complement of a small neighborhood of $F^{-1}(p)$ in $S^2$ is a smooth embedding of $D^2$ in $W \cong B^4$. Further, if we choose this neighborhood to be the inverse image of a sufficiently small neighborhood of $i(p)$ we have that $(i \circ F)(D^2 \smallsetminus \nu(F^{-1}(p)))$ intersects $\partial W$ in the knot $K$. $\square$

Then for any knots $K$ and $K'$ with $X(K)\cong X(K')$, $K$ is slice if and only if $K'$ is slice. There exists a small body of literature on producing pairs of knots $K$ and $K'$ with $X(K)\cong X(K')$, we will rely here on the dualizable patterns construction which was pioneered by Akbulut in [Akb77], developed by Lickorish [Lic79] and Gompf-Miyazaki [GM95], and recently re-interpreted by the author [Pic18]. Unknotting number one knots fit into this construction (a related statement appears in [AJOT13]); using this we prove the following.

**Proposition 1.4**. The knot $K'$ in Figure 2 has $X(C)\cong X(K')$.

![jprimeclean](figures/pic20_jprimeclean.png)

*Figure 2: The knot $K'$ shares a trace with the Conway knot*

Thus it suffices to prove that $K'$ is not slice. The advantage of this perspective is that we do not have any reason to expect $K'$ is a mutant of a slice knot, so we hope that not all slice obstructions for $K'$ will vanish. This hope is complicated by the fact that $K'$ has Alexander polynomial 1, thus all its abelian and metabelian sliceness invariants vanish. In general it is difficult to distinguish knots with diffeomorphic traces in concordance (see [Kir97], problem 1.21), however, recent work of the author [Pic18] and Miller and the author [MP18] demonstrates that Rasmussen's s-invariant and the Heegaard Floer correction terms of the double branched covers can be used to distinguish such knots. Using the s-invariant, we show 

**Theorem 1.5**. $K'$ is not slice.

The s-invariant shares many formal properties with Ozsváth-Szabó's $\tau$ invariant. It is perhaps worth remarking then that for any $K'$ with $X(C)\cong X(K')$ one can show $\tau(K')=0$. 

In Section 3 we construct $K'$ and prove Proposition 1.4. In Section 4 we compute $s(K')$ and prove Theorem 1.5. We will assume familiarity with handle calculus, for details see [GS99].

## 2. Acknowledgments

The author was reminded of this problem during Shelly Harvey's talk at Bob Gompf's birthday conference. The author is in frequent conversation with Allison N. Miller, and those insightful conversations inform this work. The author is deeply indebted to her advisor John Luecke, whose constant encouragement, context, and insights are indispensable to her work. 

## 3. Constructing K' which shares a trace with the Conway knot

We begin by recalling the dualizable patterns construction, as presented in [Pic18]. Let $L$ be a three component link with (blue, green, and red) components $B,G,$ and $R$ such that the following hold: the sublink $B\cup R$ is isotopic in $S^3$ to the link $B\cup \mu_B$ where $\mu_B$ denotes a meridian of $B$, the sublink $G\cup R$ is isotopic to the link $G\cup \mu_G$, and $lk(B,G)=0$. From $L$ we can define an associated four manifold $X$ by thinking of $R$ as a 1-handle, in dotted circle notation, and $B$ and $G$ as attaching spheres of 0-framed 2-handles. In a moment we will also define a pair of knots $K$ and $K'$ associated to $L$.

**Theorem 3.1**. [Pic18] 
$X\cong X(K)\cong X(K')$.

*Proof.* Isotope $L$ to a diagram in which $R$ has no self crossings (hence such that $R$ bounds a disk $D_R$ in the diagram) and in which $B\cap D_R$ is a single point. Slide $G$ over $B$ as needed to remove the intersections of $G$ with $D_R$. After the slides we can cancel the two handle with attaching circle $B$ with the one handle and we are left with a handle description for a 0-framed knot trace; this knot is $K'$. 

To construct $K$ and see $X\cong X(K)$, perform the above again with the roles of $B$ and $G$ reversed. $\square$

**Proposition 3.2**. For any unknotting number 1 knot $K$, there exists a link $L$ as above and 4-manifold $X$ associated to $L$ as above so that $X\cong X(K)$.

![nearc1](figures/pic20_nearc1.png)

*Figure 3: Constructing a link $L$ associated to an unknotting number 1 knot $K$. Here $D$ denotes a (blue) diagram of $K$ with a positive unknotting crossing $c$, and $w(D)$ denotes the writhe of $D$.*

*Proof.* Choose a (blue) diagram $D$ of $K$ with an unknotting crossing $c$. We will prove the claim for $c$ positive, the proof for $c$ negative is similar. Define knots $R$ and $G$ in $S^3\smallsetminus\nu(K)$ as in the left frame of Figure 3, where $R$ is a blackboard parallel of $D$ outside of the diagram. Define $X$ to be the four manifold obtained by thinking of $R$ as a one handle in dotted circle notation, and attaching 0-framed 2-handles along $K$ and $G$. Since $G$ and $R$ are a canceling 1-2 pair, we see that $X\cong X(K)$. It remains to construct a link $L$ presenting $X$, where $L$ satisfies the construction preceding Theorem 3.1.

To this end, slide $K$ over $R$ as indicated in Figure 3 to get a handle description for $X$ as in the center frame. Observe that the blue attaching sphere is isotopic to a meridian of $R$. As such, performing the indicated slide to get the right frame will yield a link $L$ with 0-framed blue attaching sphere $B$ which can be isotoped so that $B\cup R$ is isotopic to $B\cup \mu_B$, and one observes that $lk(B,G)=0$. $\square$

Thus for any unknotting number one knot $K$, one can produce a link $L$ as in Theorem 3.1, and use $L$ to produce a knot $K'$ with $X(K')\cong X(K)$. We remark that the unknotting number one knot $K$ is in fact isotopic to the knot $K$ produced from $L$ as in the proof of Theorem 3.1, though we wont rely on that here. 

*Proof of Proposition 1.4.* We now produce such a $K'$ for the Conway knot. We proceed as in the proofs of Proposition 3.2 and Theorem 3.1; in order to produce a diagram of $K'$ with small crossing number we will perform additional isotopies throughout. See Figure 4.

![jprime1](figures/pic20_jprime1.png)

![jprime2](figures/pic20_jprime2.png)

![jprime3](figures/pic20_jprime3.png)

![jprime4](figures/pic20_jprime4.png)

![jprime5](figures/pic20_jprime5.png)

![jprime6](figures/pic20_jprime6.png)

![jprime8](figures/pic20_jprime8.png)

![jprime85](figures/pic20_jprime85.png)

![jprime9](figures/pic20_jprime9.png)

*Figure 4*

  
![jprime10](figures/pic20_jprime10.png)

![jprime11](figures/pic20_jprime11.png)

![jprime12](figures/pic20_jprime12.png)

![jprime13](figures/pic20_jprime13.png)

![jprime14](figures/pic20_jprime14.png)

![jprime15](figures/pic20_jprime15.png)

*Figure 5* $\square$

## 4. Showing K' is not slice

In [Kho00] Khovanov introduced a link invariant $Kh^{i,j}(L)$ which is the (co)homology of a finitely generated bigraded chain complex $(C^{i,j}(D_L),d)$. In our notation, $D_L$ denotes a diagram of $L$ and $i$ is refered to as the homological grading and $j$ the quantum grading. Later Lee [Lee08] introduced a modification of the Khovanov differential: she considered instead a graded filtered complex $(C^{i,j}(D_L),d')$, such that $d'$ raises homological grading by 1 and for any homogenous $v\in C^{i,j}(D_L)$ the quantum grading of every monomial in in $d'(v)$ is greater than or equal to the quantum grading of $v$. As a consequence of her construction, there exists a spectral sequence with $(E^{i,j}_1(D_L), d_1)=(C^{i,j}(D_L),d)$ and $E_2^{i,j}=Kh^{i,j}(L)$ which converges to the homology of the Lee complex for $L$. We will denote this homlogy group $KhL^{i,j}(L)$. It will be relevant for us that the differentials $d_n$ of th spectral sequence have bidegree $(1,4(n-1))$ (see [Ras10] or [Shu07]). Lee proves that for any knot $K$ $KhL(K)=\mathbb{Q}\oplus\mathbb{Q}$ where both generators are located in grading $i=0$. Rasmussen used this to define an integer valued knot invariant $s(K)$ as follows.

**Theorem 4.1** ([Ras10]). For any knot $K$ the generators of Lee homology are located in gradings $(i,j)=(0,s(K)\pm 1)$. If $K$ is slice then $s(K)=0$.

*Proof of Theorem 1.5.* Let $K'$ be the knot from Proposition 1.4; to show $K'$ is not slice we will calculate $s(K')$. To begin, we compute the Khovanov homology of $K'$, using Bar-Natan's Fast-Kh routines available at [KAT]. These routines produce the polynomial $Kh(K)(t,q):=\Sigma_{i,j}t^iq^j\text{rank}(Kh^{i,j}(K)\otimes\mathbb{Q})$. We plot the values $\text{rank}(Kh^{i,j}(K')\otimes\mathbb{Q})$ in Table 1. 

**Table 1.**

|  | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 49 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 |
| 47 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 45 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 | 1 |  |
| 43 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 |  |  |  |
| 41 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 | 1 | 1 |  |  |  |
| 39 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 | 1 | 2 | 1 |  |  |  |  |
| 37 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 | 2 | 1 |  |  |  |  |  |  |
| 35 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 1 | 3 | 2 | 1 | 1 |  |  |  |  |  |  |
| 33 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 3 | 2 | 1 | 1 |  |  |  |  |  |  |  |  |
| 31 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 2 | 3 | 2 | 2 | 1 |  |  |  |  |  |  |  |  |  |
| 29 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 2 | 4 | 4 | 1 |  |  |  |  |  |  |  |  |  |  |  |
| 27 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 2 | 4 | 4 | 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |
| 25 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 3 | 5 | 3 | 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 23 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 1 | 4 | 4 | 3 | 4 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 21 |  |  |  |  |  |  |  |  |  |  |  |  |  |  | 2 | 3 | 4 | 4 | 3 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 19 |  |  |  |  |  |  |  |  |  |  |  |  |  | 3 | 4 | 6 | 4 | 1 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 17 |  |  |  |  |  |  |  |  |  |  |  | 1 | 4 | 6 | 4 | 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 15 |  |  |  |  |  |  |  |  |  |  | 2 | 4 | 5 | 3 | 2 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 13 |  |  |  |  |  |  |  |  |  | 3 | 4 | 5 | 4 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 11 |  |  |  |  |  |  |  |  | 3 | 5 | 4 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 9 |  |  |  |  |  |  | 1 | 3 | 5 | 3 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 7 |  |  |  |  |  | 2 | 3 | 3 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 5 |  |  |  |  | 1 | 3 | 3 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 3 |  |  |  | 1 | 3 | 3 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| 1 |  |  | 2 | 2 | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| -1 |  | 1 |  | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| -3 |  | 2 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |
| -5 | 1 |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |  |

Since the Lee homology is supported in grading $i=0$, we see that $s(K')\in\{0,2\}$. To demonstrate that in fact $s(K')=2$ we will use the fact that all higher differentials in the spectral sequence to the Lee homology have bidegree $(1,4(n-1))$. Consider a generator $x$ of $Kh^{0,3}(K')$. If $x$ were to die on the $n^{th}$ page of the spectral sequence ($n\ge 2$) we would have to have that either $d_n(x)\neq 0$ or there exists a $y$ with $d_n(y)=x$. Since $Kh^{i,j}(K')$ has no generators in gradings $\{1,4(n-1)+3\}$ or $\{-1,-4(n-1)-3\}$ for any $n\ge 2$, neither of these can happen. As such, $x$ survives to the $E^\infty$ page, and $s(K')=2$. $\square$

## References

- **[AJOT13]**: Tetsuya Abe, In Dae Jong, Yuka Omae, and Masanori Takeuchi. Annulus twist and diffeomorphic 4-manifolds. In *Mathematical Proceedings of the Cambridge Philosophical Society*, volume 155, pages 219–235. Cambridge University Press, 2013.
- **[Akb77]**: Selman Akbulut. On $2$-dimensional homology classes of $4$-manifolds. *Math. Proc. Cambridge Philos. Soc.*, 82(1):99–106, 1977.
- **[BL12]**: John A Baldwin and Adam Simon Levine. A combinatorial spanning tree model for knot floer homology. *Advances in Mathematics*, 231(3-4):1886–1939, 2012.
- **[BN02]**: Dror Bar-Natan. On Khovanov’s categorification of the Jones polynomial. *Algebraic & Geometric Topology*, 2(1):337–370, 2002.
- **[BN05]**: Dror Bar-Natan. Mutation invariance of Khovanov homology. *The Knot Atlas*, 2005.
- **[CL05]**: Jae Choon Cha and Charles Livingston. Unknown values in the table of knots. *arXiv preprint math/0503125*, 2005.
- **[Con70]**: John H Conway. An enumeration of knots and links, and some of their algebraic properties. In *Computational problems in abstract algebra*, pages 329–358. Elsevier, 1970.
- **[Fox62]**: Ralph H Fox. A quick trip through knot theory. *Topology of 3-manifolds and related topics*, 1962.
- **[Fre83]**: Michael H Freedman. The disk theorem for four-dimensional. *Proceedings of the International Congress*, 1:647–663, 1983.
- **[Gab]**: D Gabai. Genera of the arborescent links; Thurston WPA norm for the homology of 3-manifolds. *Memoirs/Amer. math. soc.*
- **[GM95]**: Robert E. Gompf and Katura Miyazaki. Some well-disguised ribbon knots. *Topology Appl.*, 64(2):117–131, 1995.
- **[GS99]**: Robert E. Gompf and András I. Stipsicz. *$4$-manifolds and Kirby calculus*, volume 20 of *Graduate Studies in Mathematics*. American Mathematical Society, Providence, RI, 1999.
- **[HKL10]**: Chris Herald, Paul Kirk, and Charles Livingston. Metabelian representations, twisted Alexander polynomials, knot slicing, and mutation. *Mathematische Zeitschrift*, 265(4):925–949, 2010.
- **[KAT]**: The knot atlas. *http://katlas.org/*.
- **[Kho00]**: Mikhail Khovanov. A categorification of the Jones polynomial. *Duke Math. J.*, 101(3):359–426, 2000.
- **[Kir97]**: Problems in low-dimensional topology. In Rob Kirby, editor, *Geometric topology (Athens, GA, 1993)*, volume 2 of *AMS/IP Stud. Adv. Math.*, pages 35–473. Amer. Math. Soc., Providence, RI, 1997.
- **[KL01]**: Paul A Kirk and Charles Livingston. Concordance and mutation. *Geometry & Topology*, 5(2):831–883, 2001.
- **[KL05]**: Se-Goo Kim and Charles Livingston. Knot mutation: 4-genus of knots and algebraic concordance. *Pacific journal of mathematics*, 220(1):87–106, 2005.
- **[KM78]**: Robion Kirby and Paul Melvin. Slice knots and property $\mathrm{R}$. *Invent. Math.*, 45(1):57–59, 1978.
- **[Lee08]**: Eun Soo Lee. On Khovanov invariant for alternating links. *arXiv preprint math.GT/0210213*, 2008.
- **[Lic79]**: WB Raymond Lickorish. Shake slice knots. In *Topology of Low-Dimensional Manifolds*, pages 67–70. Springer, 1979.
- **[Mil17]**: Allison N Miller. Distinguishing mutant pretzel knots in concordance. *Journal of Knot Theory and Its Ramifications*, 26(07):1750041, 2017.
- **[MP18]**: Allison N Miller and Lisa Piccirillo. Knot traces and concordance. *Journal of Topology*, 11(1):201–220, 2018.
- **[MT90]**: HR Morton and P Traczyk. The Jones polynomial of satellite links around mutants. In *New Developments In The Theory Of Knots*, pages 625–630. World Scientific, 1990.
- **[Pic18]**: Lisa Piccirillo. Shake genus and slice genus. *arXiv preprint arXiv:1803.09834*, 2018.
- **[Ras10]**: Jacob Rasmussen. Khovanov homology and the slice genus. *Inventiones mathematicae*, 182(2):419–447, 2010.
- **[Ril71]**: Robert Riley. Homomorphisms of knot groups on finite groups. *Mathematics of computation*, 25(115):603–619, 1971.
- **[Rub87]**: Daniel Ruberman. Mutation and volumes of knots ins 3. *Inventiones mathematicae*, 90(1):189–215, 1987.
- **[Shu07]**: Alexander N Shumakovitch. Rasmussen invariant, slice-Bennequin inequality, and sliceness of knots. *Journal of knot theory and its ramifications*, 16(10):1403–1412, 2007.
