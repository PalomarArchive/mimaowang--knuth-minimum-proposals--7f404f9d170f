# A proof of Knuth's minimum conjecture

There are $n\ge 1$ applicants and $n$ schools with one seat each. School priorities $Q$ are fixed strict orders. Each applicant ranks all schools in an independent uniform random order. In deferred acceptance, an unmatched applicant proposes to the next school on the list. A school keeps the applicant it ranks highest among those seen so far and rejects the rest. Let $R_i$ be the position of applicant $i$'s final school on that list, counting from one. Applicant $i$ has made exactly $R_i$ proposals.

**Theorem.** Write $T(Q)=\mathbb E\sum_i R_i$ and $H_n=\sum_{k=1}^n 1/k$. Then

$$
T(Q)\ge (n+1)H_n-n.
$$

Equality holds if and only if there are no distinct applicants $a,b,c$ and schools $x,y$ with $a\succ_x b\succ_x c$ and $c\succ_y a$. Here $a\succ_x b$ means that $x$ gives $a$ higher priority than $b$. This is [Ergin's acyclicity condition](REFERENCES.md#priorities-and-assignment) for schools with one seat.

The proof first expresses the gap as an average of signed scores. A record of who applied where determines the score. Several chains of rejected applicants can meet, which makes it hard to count the records one chain at a time. We count unions of reachable sets instead. After fixing the part of such a union downstream of its intersections, we can count the remaining choices by a determinant.

## 1. A score for each outcome

Let $I_i$ be the event that $i$ is the sole applicant to the school that admits $i$. We first show that

$$
T(Q)+\mathbb E\sum_i R_i\mathbf{1}_{I_i}=(n+1)H_n. \tag{1}
$$

Fix all rankings except $i$'s. Run deferred acceptance without $i$ until the other $n-1$ applicants all hold seats. Exactly one school $v_i$ is vacant. Now let $i$ enter. This is a permissible order of proposals in the full market. By [Gale and Shapley's applicant optimality result](REFERENCES.md#matching-and-proposal-records), every order produces the same final assignment. The set of proposals by each applicant is also the same, since it is the prefix ending at the assigned school.

Every school other than $v_i$ has already received a proposal. If $i$ proposes to $v_i$, the algorithm stops immediately. Thus $I_i$ occurs exactly when $i$ reaches $v_i$. At the moment $i$ is about to make proposal $t$, the school $v_i$ is still vacant. Conditional on the proposals so far, it is equally likely to occupy any of the $n-t+1$ remaining positions on $i$'s list. It follows that

$$
\Pr(R_i\ge t)=(n-t+1)\Pr(R_i=t,\ I_i),\qquad 1\le t\le n.
$$

Summing over $t$ gives $\mathbb E R_i=\mathbb E[(n+1-R_i)\mathbf{1}_{I_i}]$. Dividing the displayed identity by $n-t+1$ before summing also gives

$$
\Pr(I_i)=\mathbb E\sum_{t=1}^{R_i}\frac{1}{n-t+1}.
$$

To sum this last expression over applicants, use one run of the algorithm, revealing each choice only when needed. Suppose $k$ schools remain vacant just before someone makes a $t$-th proposal. All $k$ are still on that person's list, so the chance of filling one is $k/(n-t+1)$. On that event the potential $H_k$ falls by $1/k$, with $H_0=0$. The expected fall is therefore $1/(n-t+1)$. The total fall is $H_n$. Consequently $\sum_i\Pr(I_i)=H_n$, which proves (1). The unweighted count also appears in [Ortega and coauthors' work on envy](REFERENCES.md#matching-and-proposal-records).

Now insert an extra school independently at a uniform position on each applicant's list. It rejects everyone. Let $S$ be the set of people who propose to it and put $D=\sum_{i\in S}\mathbf{1}_{I_i}$. Real assignments and real proposals are unchanged. Conditional on the original lists, applicant $i$ reaches the extra school with probability $R_i/(n+1)$. By (1),

$$
\mathbb E D= H_n-\frac{T(Q)}{n+1}.
$$

The probability that $S$ is empty is $1/(n+1)$. To see this, give the extra school an arbitrary strict priority order and let it act like a real school. The two runs agree until the first proposal to this school. With $n+1$ real schools, the algorithm ends when the $n$-th distinct school is visited. At every step, conditional on hitting an unvisited school, its name is uniform among the unvisited schools. This follows because all unvisited schools remain on the current applicant's list. Each school is therefore equally likely to be the one left unvisited. Combining the two calculations yields

$$
\frac{T(Q)-[(n+1)H_n-n]}{n+1}
=\mathbb E\!\left[\mathbf{1}_{S\ne\varnothing}-D\right]. \tag{2}
$$

## 2. Which proposal records are possible?

Write $\mu$ for a bijection from applicants to real schools. For each $i$, let $L_i$ be the set of applicants who proposed to $\mu(i)$ and were rejected there. Draw an edge $i\to j$ for every $j\in L_i$. The resulting graph $G$ has the reverse orientation of the usual envy graph. We will also use a smaller graph. For each nonempty $L_i$, keep only the edge to the applicant whom $\mu(i)$ ranks highest in $L_i$. Call this the pointer graph.

A record $(\mu,G,S)$ is possible precisely when both conditions below hold.

1. Each school $\mu(i)$ ranks $i$ above every member of $L_i$.
2. The pointer graph contains no directed cycle.

To prove the criterion, arrange each applicant $j$'s real list so that exactly the schools $\mu(i)$ with $j\in L_i$ precede $\mu(j)$. Condition 1 says exactly that $\mu$ is stable. If the pointers form a cycle, give each school on the cycle to the applicant it points to. All applicants on the cycle improve. The new assignment is stable. Anyone who prefers a school to the new assignment also preferred it to the old one and was among that school's rejected applicants. A school that changed hands now has its highest-priority rejected applicant. Every other school still has its original assignee. Neither kind of school can form a blocking pair. Thus $\mu$ cannot be applicant optimal.

Conversely, suppose $\mu$ is stable and the applicant-optimal stable assignment improves the lot of a nonempty set $B$ of applicants. Everyone outside $B$ keeps the same school. For each $i\in B$, the school $\mu(i)$ now admits some member of $B$ who preferred it to their old school and hence belongs to $L_i$. The highest-priority member of $L_i$ must also belong to $B$. Otherwise that person would still have the old assignment and would block with $\mu(i)$. Following pointers within the finite set $B$ gives a cycle. This proves the criterion, a version of the [rotation argument for stable marriage](REFERENCES.md#matching-and-proposal-records).

For a possible record define

$$
c_j=\mathbf{1}_{j\in S}+\deg^-_G(j),\qquad
w(c)=\prod_j c_j!\,(n-c_j)!.
$$

The schools before $j$'s assignment on the augmented list are now specified, as are the schools after it. Permutations within either part leave the criterion unchanged. Thus exactly $w(c)$ augmented profiles give the record. There are $((n+1)!)^n$ equally likely augmented profiles. We will show that the sum of the scores in (2) is nonnegative even within each fixed vector $c$.

## 3. Counting paths that meet

Call the vertices of $S$ marked. Let $P$ consist of the marked vertices from which no directed cycle is reachable and from which no positive-length directed path ends at a marked vertex. A marked sink belongs to $P$. The number of marked sinks is exactly $D$.

Consider the nonempty vertex sets $A$ with three properties.

* No edge leads from $A$ to its complement.
* The induced graph $G[A]$ has no directed cycle.
* Its sources, the vertices with no incoming edge from $A$, are exactly $S\cap A$.

Write $r(A)$ for the number of these sources. Each such $A$ corresponds to a unique nonempty subset of $P$. Indeed, start with any nonempty $X\subseteq P$ and take the union of the sets reachable from its members, including the starting vertices. This union is closed under outgoing edges and contains no cycle. No marked vertex is reached by a positive-length path from $X$. Hence the sources are precisely $X$, and every other vertex has an incoming edge from the union. Conversely, every vertex in a finite acyclic graph is reachable from a source. Closure ensures that the sources of $G[A]$ belong to $P$ and recover exactly $A$ in this way. The correspondence counts a shared successor just once, even if many paths reach it.

Inclusion-exclusion over the nonempty subsets of $P$ gives $\sum_A(-1)^{r(A)+1}=\mathbf{1}_{P\ne\varnothing}$. The singleton sets in this sum are exactly the $D$ marked sinks. Removing them gives the following identity for every record.

$$
\mathbf{1}_{S\ne\varnothing}-D
=\mathbf{1}_{S\ne\varnothing,\ P=\varnothing}
+\sum_{A:\,|A|\ge 2}(-1)^{r(A)+1}. \tag{3}
$$

The indicator on the right is nonnegative. We next group the remaining terms across records.

## 4. What can vary when a path has two predecessors?

Fix a term of (3) with $|A|\ge 2$. Compute indegrees and ancestors inside $G[A]$. Put a vertex in $U$ if it and all its ancestors have indegree at most one. Let $W=A\setminus U$. Thus $W$ consists of all vertices of indegree at least two and all their successors. There is no edge from $W$ to $U$. All sources lie in $U$, where the graph is a forest oriented away from its roots.

There are at least two vertices in $U$. This is immediate if $W$ is empty. Otherwise take a source of $G[W]$. It must itself have indegree at least two in $G[A]$, since a path from any earlier intersection would give it a predecessor in $W$. At least two distinct predecessors therefore lie in $U$.

To form a group of terms, fix $A,U$ and, for every applicant outside $U$, the assigned school, all outgoing edges and the presence or absence of a mark. Let $V$ consist of the schools left for $U$. For each $v\in V$ also fix the set $C_v$ of rejected applicants at $v$ who lie in $W$. We index $C_v$ **by school** so that it stays with the same school when that school's assignee changes. Closure of $A$ rules out any further edges from $U$ to its complement.

The choices left in the group are the following.

1. Choose a bijection $\mu:U\to V$ that assigns each school $v$ someone it ranks above every member of $C_v$. Those eligible at $v$ form an initial segment of its ranking restricted to $U$.
2. Choose any forest on $U$ directed away from its roots, allowing the edge $i\to j$ exactly when $i\succ_{\mu(i)}j$. Mark the roots and no other vertices of $U$.

We verify that these choices give exactly the terms in the group. Restore the edges to $C_{\mu(i)}$ at each $i\in U$. The set $A$ stays closed and acyclic. Each vertex of $W$ receives the same number of edges from $U$ as before, and the graph inside $W$ is unchanged. The intersections and all their successors thus give exactly the same $W$. Since no edge leads back to $U$, its vertices satisfy the required indegree condition on all ancestors.

The pointer choices outside $A$ are fixed, even for schools that point into $A$. A path entering $A$ cannot leave and cannot cycle inside it. The record therefore still meets both conditions of Section 2. Each $j\in U$ has exactly one incoming edge from $A$ or a mark, and its incoming edges from outside $A$ are fixed. The other vertices keep both their indegrees and their marks. Consequently every coordinate of $c$ is unchanged. Finally, restricting a term to $U$ recovers its bijection and forest uniquely. The number $r(A)$ is the number of roots of that forest.

## 5. The signed forest sum

**Lemma.** Let $m\ge 2$ applicants and $m$ schools be given. For each school, choose an arbitrary initial segment of its strict priority list as the set of eligible applicants. Sum over every eligible bijection $\mu$ and every outward forest $F$ in which a parent $i$ and child $j$ satisfy $i\succ_{\mu(i)} j$. If $r(F)$ is the number of roots, then

$$
\sum_{\mu,F}(-1)^{r(F)+1}\ge 0. \tag{4}
$$

### 5.1. Sum over forests for a fixed assignment

Write $e_i$ for the $i$-th unit row vector. Let row $j$ of $L$ be the sum of $e_j-e_i$ over the allowed parents $i$ of $j$. Expand $\det(L-I)$ by multilinearity in its rows. Choosing $-e_j$ makes $j$ a root. Choosing $e_j-e_i$ makes $i$ its parent. If the choices contain a directed cycle, the rows on that cycle sum to zero. Otherwise, ordering rows and columns together with parents before children gives a triangular matrix of determinant $(-1)^{r(F)}$. This is the [matrix-forest identity](REFERENCES.md#counting-tools) in the form needed here.

Set $B_{ji}=1$ if $j\succ_{\mu(i)}i$ and $B_{ji}=0$ otherwise. Let $D_B$ be diagonal with the row sums of $B$ on its diagonal, and let $J$ be the all-ones matrix. Define

$$
K_\mu=(m-1)I-D_B+B.
$$

For each $j$ there are $m-1-(D_B)_{jj}$ allowed parents. Comparing the diagonal and off-diagonal entries gives $L-I=K_\mu-J$. Since $K_\mu J=(m-1)J$, this is $K_\mu(I-J/(m-1))$. The matrix $J$ acts by $m$ on constant vectors and by zero on vectors whose entries sum to zero. Hence

$$
\sum_F(-1)^{r(F)+1}=-\det(L-I)
=-\det K_\mu\,\det\!\left(I-\frac{J}{m-1}\right)
=\frac{\det K_\mu}{m-1}. \tag{5}
$$

For a single assignment the sign can be negative. For example, let the three schools rank applicants in the orders $2>1>3$, $1>2>3$ and $1>2>3$, with everyone eligible. Give applicant $i$ school $i$. Then

$$
K_\mu=\begin{pmatrix}0&1&1\\1&0&1\\0&0&2\end{pmatrix},
\qquad \det K_\mu=-2.
$$

We must therefore keep track of cancellation across assignments.

### 5.2. Regroup the terms by the assignment they produce

Row $j$ of $K_\mu$ is a sum of $m-1$ unit vectors, one for each school $a_j\ne\mu(j)$. Let $i=\mu^{-1}(a_j)$. If $j\succ_{a_j}i$, the vector is $e_i$ and we say that $j$ moves. Otherwise the vector is $e_j$ and $j$ stays. After expanding by rows, a term vanishes unless the selected columns form a permutation. In a surviving term, letting each applicant move to $a_j$ or stay at $\mu(j)$ therefore defines a new bijection $\nu$. The sign of the term is the sign of $\mu^{-1}\circ\nu$.

Keep the unordered pair of schools for each applicant. Write $b_j$ for the one other than $\nu(j)$. Every school that changes hands receives a higher-priority applicant, so the initial-segment assumption ensures that $\nu$ is eligible. Furthermore,

$$
\nu^{-1}(b_j)\succ_{b_j}j \qquad\text{for every }j. \tag{6}
$$

For a mover, $b_j$ is the old school, which has replaced $j$ with someone higher in its order. For someone who stays, $b_j$ already preferred its old assignee to $j$ and can only improve.

Fix an eligible $\nu$ and a choice of $b_j\ne\nu(j)$ satisfying (6). Put $h(j)=\nu^{-1}(b_j)$. Set $p_j=1$ if $j$ is eligible at $b_j$ and has highest priority there among all $k$ with $b_k=b_j$. Otherwise set $p_j=0$. Form the matrix with rows

$$
M_{j\bullet}=e_j+p_j e_{h(j)}.
$$

**The sum of all terms with these data is exactly $\det M$.** We check both directions of the count.

Given a surviving term, recover each old school $\mu(j)$ as either $\nu(j)$ or $b_j$. In the latter case $j$ was eligible at $b_j$. Every other $k$ with $b_k=b_j$ must have stayed, since only one person could leave that school. Each such $k$ lost to the old assignee $j$ in the row expansion. Thus $p_j=1$. It follows that $\nu^{-1}\circ\mu$ gives a nonzero permutation term of $M$.

Conversely, take any nonzero permutation term of $M$. It specifies an eligible bijection $\mu$ by choosing one school in each pair. The old alternative $a_j$ is uniquely determined as the other school. There are two cases.

* If $\mu(j)=b_j$, the expansion must send $j$ to $\nu(j)$. The old assignee $k$ of $\nu(j)$ has $b_k=\nu(j)$ because $k\ne j$. Applying (6) to $k$ shows that $j$ wins there.
* If $\mu(j)=\nu(j)$, the expansion must leave $j$ in place. If $b_j$ kept its assignee, (6) says that $j$ loses there. If it changed hands, its old assignee $k$ has $b_k=b_j$ and $p_k=1$. By the definition of $p_k$, that school preferred $k$ to $j$. Again $j$ loses.

Thus the row choices reproduce exactly $\nu$ and $b$. The two permutations are inverses and have the same sign. This also explains why we keep the pairs of schools even when several alternatives contribute identical unit vectors to a row.

### 5.3. Each new group has nonnegative sum

Write $R=M-I$. Each row of $R$ has at most one nonzero entry, equal to one. For $0\le t<1$, the equation $(I+tR)x=0$ implies $\|x\|_\infty\le t\|x\|_\infty$, hence $x=0$. The determinant of $I+tR$ starts at one and cannot change sign on this interval. Continuity at $t=1$ gives $\det M\ge 0$.

One can also see the cancellation directly. A permutation term uses off-diagonal entries only on disjoint cycles of $j\mapsto h(j)$ whose members all have $p_j=1$. Each such cycle $C$ can be taken or omitted, so it contributes a factor $1+(-1)^{|C|-1}$. This is zero for even cycles and two for odd cycles.

Summing over the groups gives $\sum_\mu\det K_\mu=\sum_{\nu,b}\det M\ge 0$. Equation (5) now proves the lemma.

## 6. The lower bound and the equality cases

For every fixed $c$, the groups of Section 4 partition the terms with $|A|\ge 2$ in (3). The signed forest lemma makes each group sum nonnegative. The remaining indicator is nonnegative for each individual record. Multiplying by the common weight $w(c)$, summing over $c$ and applying (2) proves the bound. When $n=1$ there are no terms with $|A|\ge 2$.

### A cycle forces strict inequality

Suppose $a\succ_x b\succ_x c$ and $c\succ_y a$. Set $\mu(a)=x$ and $\mu(c)=y$, completing the bijection arbitrarily. Take

$$
L_a=\{b,c\},\qquad L_c=\{a\},\qquad S=\{a\},
$$

with all other rejection sets empty. The pointer graph consists of $c\to a\to b$ and isolated vertices, so the record is possible. The full graph also has $a\to c$. The only marked vertex lies on a cycle, so $P=\varnothing$. This record has positive weight and contributes one to the first term of (3). All the group sums remain nonnegative. The gap in (2) is therefore strictly positive.

### Acyclic priorities attain the bound

We use the adjacent-pair description of acyclic priorities given in [Ortega, Ziegler, Arribillaga and Zhao, Appendix A.4, proof of Proposition 3](https://arxiv.org/pdf/2407.19831#page=34). Fix one school's order as a reference. Only neighbors in this order can be reversed elsewhere, since an intervening applicant would give a forbidden triple. Two reversed pairs cannot overlap. Indeed, suppose the reference order is $a>b>c$ on three consecutive applicants. A school reversing $a,b$ must rank them $b>a>c$, since $a$ must stay ahead of $c$. A school reversing $b,c$ would then put $c$ above $b$, contradicting acyclicity. Thus all schools order the same blocks of size one or two, and may disagree within pairs.

Let the blocks enter in this common order. No later block can displace a member of an earlier one. Suppose $k$ schools are vacant when a block enters. Within the list restricted to these schools a singleton gets choice one. Two applicants get a total rank of two unless they choose the same vacant school first. This happens with probability $1/k$, and in that case the unsuccessful applicant gets the second choice among the vacant schools. Their expected total restricted rank is $2+1/k$.

The positions of the $k$ vacant schools in a new applicant's full ranking are independent of their relative order. Their $k+1$ gaps contain $n-k$ other schools in an exchangeable pattern, so the expected position of the $s$-th vacant school is $s(n+1)/(k+1)$. The block's expected contribution to the full rank sum is therefore $(n+1)/(k+1)$ for a singleton. For a pair it is

$$
\frac{n+1}{k+1}\left(2+\frac{1}{k}\right)
=(n+1)\left(\frac{1}{k+1}+\frac{1}{k}\right).
$$

A pair accounts for the same two summands as two successive singletons. Over all blocks the total is $(n+1)\sum_{k=1}^n 1/(k+1)=(n+1)H_n-n$. This completes both directions of the equality criterion.

## Where to look in Lean

[`Challenge.lean`](Challenge.lean) uses the original convention that a permutation maps each candidate to a zero-based rank. The counter `next` increases once per proposal, so the final count for an applicant is the one-based assigned rank. The algorithm iterates the transition $n^2$ times and idles after completion. [`Proof.lean`](Proof.lean) proves termination for that transition and works throughout with finite sums. It uses the following declarations in the `KnuthDA` namespace.

| Argument | Lean declarations |
| --- | --- |
| Termination and the least proposal counts compatible with a stable outcome | `terminal`, `least_result` |
| Rank identity and the extra rejecting school | `First.singleton_identity`, `Ghost.empty_total`, `Ghost.ghost_balance`, `Ghost.minimum_iff_ghost_orders` |
| Exact count of the lists giving a record | `ListCount.num_orders`, `Bridge.record_iff`, `Bridge.record_identity` |
| Inclusion-exclusion and regrouping | `Graph.score_decomp`, `Rec.count_eq`, `Rec.terminal_nonneg`, `Rec.records_nonneg` |
| Forest determinant and the reverse count | `Signed.det_A`, `Signed.det_factor`, `Signed.recount`, `Signed.revMat_nonneg`, `Signed.signed_forests` |
| A strictly positive contribution | `Rec.witness`, `Rec.records_pos`, `strict_of_cycle` |
| Equality for acyclic priorities | `block_expected`, `acyclic_expected` |
| The two conclusions | `minimum_proposals`, `minimum_equality_iff` |

The formal proof expands a transposed matrix by columns. For acyclic priorities it pairs preference profiles to show that resolving each two-person block in a common order preserves the expectation. Both choices give the same conclusions as the calculations above. [`Solution.lean`](Solution.lean) exposes the results under the names in `KnuthStableMarriage`.
