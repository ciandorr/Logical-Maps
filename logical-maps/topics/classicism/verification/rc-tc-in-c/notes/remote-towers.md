# Well-orders on possible active conditions

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

All the new arguments through §5 take place at the evaluation point in C. Write $b\le c$ for $\Box(b\to c)$ and $\Box_c P$ for $\Box(c\to P)$. The crucial detail here is that neither $c$ nor $b$ need hold at the point. Fix an inhabited type $\sigma$, a selector graph $K$ and equivalence $E$ at this type. Assume $\Box_c$ of the assertion that $K$ selects, $E$ is an equivalence and $E$ has no transversal. Call this activity on $c$. Under the original separation hypothesis one has a true active $g$ and can therefore take any possible $c\le g$.

## 1. A well-order even on a false condition

Use the forest $U_c$ on the node type $\nu$ over $\sigma t$ from [universal-forest](universal-forest.md). Write $C^c_x$ for the strict predecessor predicate, and $<_c$ for the forest relation. Each comparison implies $c$ and persists at all later $c$ occurrences. A branch here is a predicate $S$ necessarily satisfying the following conditions. Its members are forest nodes at $c$, persist as members between $c$ occurrences, and constitute an initial chain. There is a term $s_c(S)$ in $U_c$ such that $C^c_{s_c(S)}=S$ as entities. The construction of $s_c$ requires activity and existence at $\sigma$, with no need for $c$ itself to be true. It satisfies $s_c(C^c_x)=x$ for every $x\in U_c$.

Order branches by necessary inclusion $\sqsubseteq$, with $\sqsubset$ the strict part. Write
$$
 f_c(S)= S\lor (\lambda z.\,c\land z=s_c(S)).
$$
It is a branch by the cut identity, and strictly larger if $c$ is possible by irreflexivity at $s_c(S)$. Define $T_c$ by ordinary intersection of all fields of branches closed under this operation and existing least upper bounds of admitted subfamilies **among branches**. Include the empty subfamily. The results on ordinary towers in [PersistentChain.lean](../lean/PersistentChain.lean) give the following.

* $T_c$ is well-ordered under $\sqsubset$, internal to the current point. It has no last element. For $A,B\in T_c$ with $A\sqsubset B$, one has $f_c(A)\sqsubseteq B$. In particular $\Box_c(s_c(A)<_c s_c(B))$.
* When $c$ is true, $T_c$ is isomorphic to $H_c$ of [current-height](current-height.md) by $S\mapsto s_c(S)$ and $x\mapsto C^c_x$. This uses BranchTower.exactly and the endpoint equations. When $c$ is false, every member of $T_c$ has empty current extension.

Let $\theta(c)$ denote the order type of $T_c$ at the current point. The next sections establish that this is independent of the selector, failed equivalence and even type supporting the activity hypothesis. No use of a choice schema on $c$ is implicit in the construction.

## 2. The exact missing join

Write $J_c(A,S)$ for the assertion that $S$ is the least upper bound **among all predicates**, under necessary inclusion, of the predicates $\lambda z.(c\land z=a)$ for $a$ currently in $A$. Equivalently,
$$
 (\forall a\in A\,\Box_c S(a))\quad\land\quad
 \forall P\big((\forall a\in A\,\Box_c P(a))\to S\sqsubseteq P\big).
$$
Set $L_c=\{s_c(A):A\in T_c\}$ and $L_c(B)=\{s_c(A):A\in T_c,\ A\sqsubset B\}$. For every possible active $c$,
$$
          \forall B\in T_c\, J_c(L_c(B),B),\qquad
          \neg\exists S\,J_c(L_c,S).                         \tag{1}
$$
The first upper bound follows from the pivot property of §1. For leastness use tower induction, carrying the assertion of membership in the tower too. At a successor $f_c(B)$, a proposed upper bound $P$ bounds all the earlier singletons below $B$, hence $B$ by induction, and also the singleton of $s_c(B)$ since $B\sqsubset f_c(B)$. At a least upper bound $B$ of a subfamily $Z$ among branches, the induction hypotheses give $Q\sqsubseteq P$ for each $Q\in Z$, since all its earlier stages are strictly below $B$. To handle a $P$ that is not a branch put
$$
  B'(x)=B(x)\land\Box_c(P(x)\land\forall y<_c x\,P(y)).
$$
This is a branch by transitivity and edge persistence, and $B'\sqsubseteq P$. Each $Q\in Z$ is necessarily included in $B'$ by persistence and initiality of $Q$ and $Q\sqsubseteq P$. Leastness among branches gives $B\sqsubseteq B'\sqsubseteq P$.

Suppose now $J_c(L_c,S)$. Then $S$ is a branch. For support, membership in $U_c$ and persistence, respectively use the three upper bounds $c$, $U_c(x)$ and $\Box_c S(x)$ in the join test. Every $B\in T_c$ is necessarily included in $S$ by the first part of (1). Thus $\forall y<_c x\,S(y)$ holds throughout $c$ for each $x\in L_c$ by the endpoint identity. Use this predicate as upper bound for initiality. For comparability use the two-variable version of the join test from AtomicJoin.two, since all pairs from $L_c$ are forced equal or comparable on $c$. Hence $S$ is the least upper bound of the entire tower among branches. Indeed any such upper bound bounds every $f_c(A)$ and therefore also the guarded singletons of $L_c$. Closure would give $S\in T_c$ and $f_c(S)\sqsubseteq S$, a contradiction.

## 3. Recognizing a list

Let $(D,r)$ be any admitted well-order with term $F$ taking its members into $U_c$. Assume for every $i\in D$ that
$$
                   J_c(\{F(j):j\in D,\ j\,r\,i\},C^c_{F(i)}).   \tag{2}
$$
Then $i\mapsto C^c_{F(i)}$ is an order isomorphism onto an initial segment of $T_c$. Moreover this segment is proper exactly if the entire image $F[D]$ has a join $J_c$.

Indeed the cut at $i$ is the least upper bound among branches of $f_c(C^c_{F(j)})$ for $j\,r\,i$ in $D$. It bounds each by the forced edge in (2) and transitivity. Any upper bound for the successors bounds the singletons so (2) gives leastness. Ordinary induction now puts all the cuts into $T_c$. Growth is strict by possibility of $c$ and irreflexivity. If some $Q\in T_c$ precedes a listed cut, take the first listed cut strictly above it. If no earlier listed cut equals $Q$, they are all strictly below $Q$, hence even their successors are bounded by $Q$ by the pivot property. This contradicts the least upper bound formula. Thus the image is initial. The first unlisted member, if any, is the join of all the listed labels by (1). If there is no such member, the image of the labels is $L_c$ by the inverse endpoint equation and (1) prohibits the join.

## 4. Compressing an entire relation with one term

For a legal relation $r$ on an arbitrary type at $c$ there is a term $R$ into $U_c$ with
$$
 \Box\forall u\big(u<_c R(y)\ \leftrightarrow\
                \exists x\,(x\,r\,y\land R(x)=u)\big)             \tag{3}
$$
for every $y$. Legality requires the necessary order and persistence laws and accessibility of the sources of all edges as in [universal-forest](universal-forest.md). It makes every label accessible by one application of progressivity. There is no requirement of linearity of the entire domain.

For each $y$ apply the compression in [universal-forest](universal-forest.md) §4 to its strict cut. Put $R(y)$ equal to the resulting rank at the spare top and $P_y(x)$ equal to the rank in this compression of the row indexed by $x$. These are terms in the indicated arguments. The target relation has exactly the encoded members below the spare top. Below the row for $x\,r\,y$ are exactly the encoded $z$ with $z\,r\,x$. For the latter assertion use faithfulness of the selected masks and transitivity of $r$. Lifting along rank in the forest gives
$$
 C^c_{R(y)}=\{P_y(z):z\,r\,y\},\qquad
 x\,r\,y\Rightarrow C^c_{P_y(x)}=\{P_y(z):z\,r\,x\}
$$
in extension at each point.

Use modal induction on $x$ to get $\forall y(x\,r\,y\to P_y(x)=R(x))$. If $x\,r\,y$, at every further $c$ point that edge still holds. Each $z\,r\,x$ there satisfies $z\,r\,y$, and the induction hypothesis gives $P_y(z)=R(z)=P_x(z)$. Thus the cut at $P_y(x)$ and that at $R(x)$ agree at that point. At further points off $c$ both cuts are empty. Necessary agreement gives identity by forest extensionality. All assumptions used in this induction are necessary, including existence at the target type by transport of one witness. This proves (3). In particular the choice of a larger enclosing cut has no effect on the rank of a member.

## 5. Arbitrary restrictions and exact tests for growth

Suppose $b\le c$ is possible. Source and target may use different types and activity witnesses. Apply §4 with target guard $b$ and source relation $x\,r\,y$ given by $b\land x<_c y$, legal by restriction. Write $R_{cb}$ for the resulting term. With $A\in T_c$ set
$$
    F(A)=R_{cb}(s_c(A)), \qquad t_{cb}(A)=C^b_{F(A)}.
$$
Then $t_{cb}$ is an order isomorphism onto an initial segment of $T_b$. Also
$$
 \theta(c)<\theta(b)\quad\longleftrightarrow\quad
                    \exists S\,J_b(F[T_c],S).                    \tag{4}
$$
For proof, the proper joins in (1) restrict to $b$ simply by conjoining $b$, using $b\to P$ as test on $c$. The term image of a singleton join is the join of the images of the labels, by testing with $P\circ R_{cb}$. By (3) that image of $b\land C^c_{s_c(A)}$ is precisely $C^b_{F(A)}$. Thus (2) holds and §3 gives the conclusions. At equal guards take both directions to obtain independence of the base under activity. As usual, comparison of the order types uses internal initial-segment comparison of well-orders.

Existence of $J_b$ for $L_c$ itself suffices for strict growth by taking the image. If the source and target have the same type and witnesses and $b$ persists between $c$ occurrences, the converse holds too. Indeed at every $b$ point, $b=c$ as propositions by necessary equivalence. The restricted relation reduces there to $<_c$ as an entity and the compression at each node $x\in U_c$ gives $x$ itself by the endpoint identity. Consequently
$$
 t_{cb}(A)=(\lambda z.\,b\land A(z)),\qquad
 \theta(c)<\theta(b)\ \longleftrightarrow\ \exists S\,J_b(L_c,S).
                                                               \tag{5}
$$
The equality is an identity of predicates. The test uses only the values of the original labels at $b$ points. The join in (5), if present, is the first missed stage in $T_b$.

For example, if $b,d$ persist on $c$, are possible, refine $c$ and cover $c$ necessarily, then
$$
                 \theta(c)=\min(\theta(b),\theta(d)).
$$
If both increased, the joins in (5) would paste to a join of $L_c$ on $c$ by JoinDomain.paste and restriction, contradicting (1). This applies also to the union of finitely many possible conditions persistent between occurrences of a common guard. It does not assert the same for arbitrary covers.

## 6. Positions that pass full weak inextensibility

Now take a true active $g$ and a possible false $c\le g$ that persists between $g$ occurrences. Take $x\in U_g$. Use the windows $\mathcal Q=\{q:q\land c\le q\le g\}$ of [recognized-positions](recognized-positions.md). Write $\mathrm{WI}_c(A)$ for the assertion that each predicate $P$ with $\Box_c P(i)$ for all current $i\in A$ has $\Box_c\forall i\in A\,P(i)$. Under RC on propositions and the hypothesis that each well-orderable family of truths has a common true refinement,
$$
 \begin{aligned}
 &\exists q\in\mathcal Q\ \exists y\in U_q\
       [\Box_c(y=x)\land\mathrm{WI}_c(C^q_y)]\\
 &\qquad\longleftrightarrow\quad
       \exists B\in T_c\ \Box_c(x=s_c(B)).                       \tag{6}
 \end{aligned}
$$
Thus these positions throughout all the windows are measured by one order independent of $x$. When the two conditions hold, the position of $B$ is precisely the present height of **any** witness $y$.

The implication from left to right needs no common refinement or RC. At $c$ points $q=c$ as entities. Every current predecessor of $y$ inherits WI on $c$ for its own cut, by testing implications as in [guarded-orders](guarded-orders.md) §7. For such a predecessor $a$, or $a=y$, observe that $C^c_a$ is the least upper bound among branches of all $f_c(C^c_i)$ for current $i<_q a$. In fact $s_c(C^c_i)=i$ throughout $c$ by membership of $i$ there and the inverse equation, and $i<_c a$ holds throughout $c$. For leastness apply WI on $C^q_a$ to a proposed upper bound and use $q=c$ at $c$. By induction $C^c_a\in T_c$, in particular giving the claimed position at $y$. The same least upper bound argument shows that these cuts map the current predecessors of $y$ strictly increasingly onto every earlier stage, by the first-omission argument in §3. No two stages can have endpoints forced equal on $c$ by the forced comparison between them and possibility. This proves uniqueness of the position.

For the converse, take $A=L_c(B)$ and order it by strict inclusion of the predecessor predicates in the necessary order. This is well-ordered by §1 and the inverse endpoint identity. On $c$ these labels are all below $x$ in $U_g$ and their comparisons hold there, by the right hand side of (6) and $c=g$ there. By (1) every upper bound of their singletons necessarily contains $C^g_x$ throughout $c$. Apply the joined order of [forced-order](forced-order.md) §3 to $A$. At a true condition disjoint from $c$ the combined order is a persistent presentation of $A$, and throughout $c$ it is the original forest order. The resulting endpoint $y$ in the window $q$ agrees with $x$ throughout $c$. The term on the original labels takes them into $C^q_y$ now and equals the identity on those labels throughout $c$ by [recognized-positions](recognized-positions.md) §3. Thus the premise of WI for $C^q_y$ implies the upper bound test for all members of $A$, which gives the WI conclusion by the preceding observation.

## 7. Verification and limits

RemoteTower, SmallRank, Catalogue, RemoteMap, FixedRegion, LabelOrder and ExactProxy have 61 new theorems. All pass both audits in Lean 4.33.1. Equations (1)–(3), the initial map, surjectivity versus the missing join in (4)–(5), the predicate identity and both implications of (6) are checked. The order-type language, finite union corollary and uniqueness and height observation after (6) use the elementary comparison arguments given above.

The construction gives a well-order even on a false region. It does not show a single condition witnessing the existence of the missing join for the entire original tower. There is also no derivation here of the common-refinement assumption from RC.
