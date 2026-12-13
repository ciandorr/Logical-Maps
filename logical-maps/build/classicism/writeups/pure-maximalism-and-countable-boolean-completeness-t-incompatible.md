# Maximalism excludes a countable join of propositions

It was already known that pure Maximalism is incompatible with Boolean Completeness at all relational types, and indeed with Countable Boolean Completeness: Countable Boolean Completeness gives the Necessity of Arithmetic ([[countable-boolean-completeness-implies-necessity-of-arithmetic]]), which pure Maximalism refutes ([[possibility-and-necessity-of-arithmetic-incompatible]]). What is new here is that the type-$t$ case of Countable Boolean Completeness, [[countable-boolean-completeness-t]], is already enough.

At every pure Maximalist point, one fixed, purely definable family of propositions indexed by the Frege numbers of individuals has no least upper bound. So pure Maximalism is incompatible with local Countable Boolean Completeness at type $t$, already with countability relative to $e$, and so is signature Maximalism, which includes the pure possibility instances. The proof has three steps.

1. A pure sentence $G$ and pure numerical labels $J(n)$ such that, under $G$, distinct numbers have incompatible labels and every label is necessarily possible. A partition model shows that $G$ is consistent with C.
2. At a pure Maximalist point, Countable Boolean Completeness at type $t$ gives a least upper bound $s$ of the propositions $G\land J(n)$, $n\in\mathbb N_e$, a family countable relative to $e$. This is its only use. Leastness of $s$ yields a Barcan inference for numerical quantifiers restricted by $G$.
3. With that inference, Goodsell's induction gives every arithmetic sentence the same truth value at all possible $G$-points. But Maximalism makes a Rosser sentence possibly true and possibly false together with $G$.

The sections under "Further observations" strengthen the result in several directions; none of them is needed for it.

## A pure recurrent numerical label

Write $N=\mathbb N_e$, $S=\operatorname{Suc}_e$ and $I=I_e^*$. Call a property of individuals infinite when no member of $N$ counts it. Let $D(k)$ say that there are a property $U$ counted by $k$ and a binary relation $R$ on individuals such that the properties $R(x,-)$, for $Ux$, are infinite and pairwise disjoint for distinct $x$. Put

$$
 J(n)=D(Sn)\land\forall k\in N.\,D(k)\to k\le Sn,\qquad
 G=\Box\bigl(\mathrm{C5}\land I\land\forall n\in N.\,\Diamond J(n)\bigr).
$$

Here $\mathrm{C5}$ may be taken as the single sentence $\Box\mathrm{ND}_t$, which gives the map's C5 consequences. Given $I$, $J(n)$ and $J(m)$ together give $Sn=Sm$ by the two maximality clauses, hence $n=m$. By 4, $G$ implies $\Box G$, so every point accessible from a $G$-point is a $G$-point. Under $G$, each proposition $d_n=G\land J(n)$ with $n\in N$ is possible. Two further C5 consequences are used below: under $G$, every identity between propositions and every negated such identity is necessary, and $\Diamond\Box A\to\Box A$.

**$G$ is consistent.** Let $A$ be a countably infinite set of individuals. The worlds of a single S5 clique are the ordered partitions of $A$ into finitely many nonempty infinite blocks. Individuals and relations transport identically between worlds. The permutations of $A$ act on the worlds and recursively on the types. At a relational type with joint argument domain $L$, the domain consists of the subsets of $W\times L$ fixed by the pointwise stabilizer of some finite subset of $A$. A term evaluated on parameters is invariant under their common stabilizer, including when it quantifies over a whole domain, so abstraction stays within the domains. Distinct relations differ on some tuple at some world. This is the finitely supported S5 semantics of [the profinite Boolean model](profinite-s5-boolean-algebras.html).

The constant property holding of exactly the standard numerals has empty support, since the numerals are closed pure terms, and it is inductive; so $N$ consists of exactly these numerals at every world. Every finite subset of $A$ is a constant extension with finite support. Hence, by induction on standard $m$ (the Frege successor removes a single instance), the $m$th numeral counts exactly the $m$-element extensions. So the numerals are distinct, $I$ holds everywhere, and a property of individuals is infinite exactly when its extension is infinite.

Let $w=(B_1,\ldots,B_h)$. Every unary extension at $w$ is finite or cofinite on each block, because the permutations that fix its finite support and preserve each block act transitively on the rest of the block. So every infinite extension is cofinite on some block, and two disjoint infinite extensions cannot be cofinite on the same block. Conversely, for $k\le h$, choose $k$ individuals as tags and match them to $k$ different blocks. The set of tags is a property in the model. The extension associating each tag with its block extends to a relation supported by the tags: on the orbit of $w$ under permutations fixing the tags, transport the extension equivariantly, and use the empty extension elsewhere. This is well defined because the stabilizer of an ordered partition preserves each block. Hence $D(\bar k)$ holds at $w$ exactly when $k\le h$, and $J(\bar n)$ holds exactly at the worlds with $n+1$ blocks. Every such world is accessible from every world, so $G$ holds.

## What a least upper bound would imply

Let $r$ be a pure Maximalist point, and suppose $s$ is a least upper bound there of the family

$$
      \lambda p^t.\,\exists n\in N.\,p=d_n.
$$

This is a single closed pure family, indexed by the term $n\mapsto d_n$. Countable Boolean Completeness at type $t$, with countability relative to $e$, gives its least upper bound $s$: the family is countable relative to $e$ because, as shown next, the indexing is injective. Maximalism gives $\Diamond G$, hence $I$ at $r$ by the C theorem $\Diamond I\to I$. Each $n\in N$ remains a number at a $G$-point, where $d_n$ is possible; so each $d_n$ is nonzero. Distinct numbers at $r$ remain distinct at accessible points where $I$ holds, so by uniqueness of the labels under $G$ the propositions $d_n$ for distinct $n$ are disjoint. In particular the indexing is injective.

**Step 1: $s$ covers the label of every possible number.** Each upper-bound fact $d_n\le s$, for $n\in N$ at $r$, is an identity and so necessary. Let

$$
      T=\exists k\in N.\,J(k)\land d_{Sk}\le s.
$$

For each $n\in N$, $d_n\le T$: wherever $d_n$ holds, $J(n)$ holds, $n$ is still a number and $d_{Sn}\le s$ still holds. By leastness $s\le T$, and this too is necessary. Now take any accessible $G$-point and argue there by induction on the property $\lambda n.\,d_n\le s$. The base case $d_0\le s$ holds there. Suppose $d_n\le s$, and take a point where $d_n$ holds. There $s$ holds, hence $T$; by uniqueness its witness $k$ is $n$, so $d_{Sn}\le s$. Thus $d_{Sn}\le s$ is possible at the $G$-point, and by C5 it holds there. So at $r$

$$
            \Box\bigl(G\to\forall n\in N.\,d_n\le s\bigr).
$$

This step reaches numbers that are not numbers at $r$: it combines leastness at $r$ with Peano induction at the accessible point.

**Step 2: a guarded numerical Barcan inference.** Let $X(n)$ be any formula with parameters at $r$, and suppose that at $r$, $\forall n\in N.\,\Box(G\to X(n))$. Let

$$
       T_X=\exists k\in N.\,J(k)\land\Box(G\to X(k)).
$$

By 4, each $d_n$ entails $T_X$, so $s\le T_X$. Take any accessible $G$-point and any number $n$ there. By Step 1, $d_n\le s$; at a point where $d_n$ holds, $s$ and hence $T_X$ hold, and uniqueness gives $\Box(G\to X(n))$. So $\Diamond\Box(G\to X(n))$ at the $G$-point, hence $\Box(G\to X(n))$ by C5, hence $X(n)$. We have proved at $r$

$$
 (\forall n\in N.\,\Box(G\to X(n)))\quad\Longrightarrow\quad
 \Box\bigl(G\to\forall n\in N.\,X(n)\bigr).
$$

Lean verifies the countability predicate for this family at its counting type, and the numerical Barcan inference from its join. [Guarded Barcan derivation](../lean/Classicism/Results/Research/RecurrentCells.lean)

## Arithmetic gives the contradiction

For every arithmetical formula $A$ and tuple $\bar n$ of numbers at $r$, either $\Box(G\to A(\bar n))$ or $\Box(G\to\neg A(\bar n))$. The proof is by induction on $A$. For numerical identity and the graphs of the arithmetic operations, this follows from the persistence of numberhood, distinctness and arithmetic facts under $G$, by [Goodsell's arithmetic lemmas](countable-boolean-completeness-implies-necessity-of-arithmetic.html). Boolean connectives are immediate. For a universal quantifier: if every number at $r$ gives the positive disjunct for the instance, the guarded Barcan inference applies; otherwise some number gives the negative disjunct, and since it remains a number, the universal is false at every $G$-point. This is Goodsell's induction for the Necessity of Arithmetic with $G$ as guard. The Lean theorem `one_join_decides_arithmetic` composes the join argument with induction on the map’s arithmetic syntax; it covers every closed arithmetic sentence and derives the atomic facts for the addition and multiplication graphs. [Guarded arithmetic induction](../lean/Classicism/Results/Research/GuardedArithmetic.lean) · [Proof from one join](../lean/Classicism/Results/Research/RecurrentArithmetic.lean)

The arithmetical sentences $A$ such that pure C proves $G\to A$ form a recursively enumerable extension of Peano arithmetic, which is consistent by the partition model and includes PA since $G\to I$. By Rosser's theorem, choose a closed arithmetical $A$ independent of it. Then $G\land A$ and $G\land\neg A$ are C-consistent pure sentences, so Maximalism makes both possible at $r$, contradicting the uniform verdict just proved. Given the C-consistency of these two sentences, Lean verifies the inconsistency of the pure Maximalism and local propositional Boolean Completeness schemas; the partition model and the appeal to Rosser's theorem are the ordinary mathematical inputs. [Inconsistency from the two consistent possibilities](../lean/Classicism/Results/Research/RecurrentPossibility.lean)

This is the effective-arithmetic argument of the map's [Maximalism incompatibility with Necessity of Arithmetic](../index.html#result/possibility-and-necessity-of-arithmetic-incompatible).

## Further observations

The rest of this page strengthens the result; none of it is used above.

### A single sentence without a complete predecessor

With $A$ the independent sentence from the proof, put
$$
P=\Diamond(G\land A)\land\Diamond(G\land\neg A).
$$
$P$ is a C-consistent pure sentence, since it holds at every pure Maximalist point. If $P$ is possible at a point, both possibilities hold there by 4. They give $\Diamond G$, and the proof above used Maximalism only for $\Diamond G$ and these two possibilities. So no point with local propositional Boolean Completeness can see $P$.

**Disjoint incomplete intervals.** At each pure Maximalist point there are arbitrarily many disjoint principal intervals exhibiting the obstruction. Let $H$ be $G$, or $G\land\Diamond q$ for a closed pure $q$ with $H$ consistent. $H$ persists, since under C5 possibilities are necessary, and every $J(n)$ remains necessarily possible under it. The proof with $H$ in place of $G$ shows that the family $H\land J(n)$, $n\in N$, has no least upper bound in the principal interval below $H$: for any upper bound $u$ in the whole algebra, $u\land H$ is an upper bound in the interval, so a least upper bound in the interval would be one in the whole algebra.

By Rosser's theorem for C under the guard $H$, choose a closed arithmetical $B$ with $H\land B$ and $H\land\neg B$ both consistent. Each persists, by the Necessity of Arithmetic under C5 and $I$ ([[c5-implies-necessity-of-arithmetic]]), and keeps the recurrence of every $J(n)$. At a pure Maximalist point they are disjoint nonzero propositions whose principal intervals both lack the corresponding countable joins. Repeating the construction at each finite node, in the metatheory, gives a binary tree of such incomplete intervals below $G$.

### Every infinite subfamily of the standard cells lacks a supremum

Let $\bar k$ be the $k$th standard numeral at $r$. For every infinite set $K\subseteq\mathbb N$ in the metatheory, the set $\{d_{\bar k}:k\in K\}$ has no least upper bound among **all** propositions at $r$, ordered by necessary implication, even though $K$ need not be the extension of any property at $r$.

Suppose $s$ were its least upper bound. The standard cells are nonzero and pairwise disjoint. So $d_{\bar k}\le s$ for $k\in K$, and for standard $k\notin K$, $\neg d_{\bar k}$ is an upper bound, so $d_{\bar k}\le\neg s$. These identities are necessary, and each $d_{\bar k}$ remains possible at every accessible $G$-point. So at each such point the numerical property $Q(k):=(d_k\le s)$ holds, among the standard numbers, of exactly those in $K$.

Within the $G$-cone every arithmetic formula with $Q$ as an extra predicate has a settled truth value on numbers. $Q(k)$ is an identity of propositions, so under C5 both it and its negation are necessary, and the usual induction establishing settled truth extends to $Q$, using the Barcan formula for numerical quantifiers. This covers the order and counting predicates below.

The proposition
$$
           T=\exists k\in N.\,J(k)\land\exists l\in N.\,k<l\land Q(l)
$$
is an upper bound of the selected cells: for $k\in K$ choose a larger $l\in K$; wherever $d_{\bar k}$ holds, $\bar k<\bar l$ and $d_{\bar l}\le s$. So $s\le T$. At an accessible $G$-point, suppose $Q(k)$. At a point where $d_k$ holds, $s$ and hence $T$ hold; the unique $J$-index there is $k$, so some $l>k$ has $Q(l)$. By settledness, this holds back at the $G$-point. So at every accessible $G$-point $Q$ is nonempty with no largest member.

Peano arithmetic with induction for $Q$ then gives, for every $n$, exactly one $n$th $Q$-member in increasing order, starting at rank zero. A rank predicate counts $Q$ below $k$ using coded finite bit sequences; induction with $Q$ as parameter supplies the membership code on each such interval; least-number induction gives the first $Q$-member and the least one above any given member, so every rank exists. Write $L(k,n)$ for "$k$ is the $n$th $Q$-member"; it is settled within the cone. For standard $k\in K$, its rank is the standard number of members of $K$ below $k$, since $Q$'s values on the finitely many standard numbers below $k$ are fixed.

Let $X(n)$ be any formula with parameters at $r$, and suppose that $\Box(G\to X(\bar i))$ holds at $r$ for each standard $i$. Then
$$
 T_X=\exists k,n\in N.\,J(k)\land L(k,n)\land\Box(G\to X(n))
$$
is another upper bound of the selected cells: on $d_{\bar k}$ take the standard rank of $k$ and the corresponding premise. So $s\le T_X$. At an accessible $G$-point and for any number $n$ there, let $k$ be the $Q$-member of rank $n$, and take a point where $d_k$ holds. There $s$ and hence $T_X$ hold, and uniqueness of the $J$-index and of the rank give $\Box(G\to X(n))$. By C5, $X(n)$ holds back at the $G$-point. This is a guarded $\omega$-rule for every $X$.

Now induct in the metatheory on arithmetic formulas at standard inputs. The atomic cases take their standard values at every $G$-point. A universal true in standard arithmetic holds by the guarded $\omega$-rule applied to its standard instances; a false one has a standard counterexample. So every accessible $G$-point agrees with standard arithmetic on all sentences. But Maximalism makes both signs of the independent sentence for the consistent effective $G$-theory possible together with $G$, a contradiction.

**Principal intervals.** If a proposition $p$ at $r$ lies above infinitely many standard cells, its principal interval $[\bot,p]$ is not externally countably complete: for any infinite subfamily below $p$ and any upper bound $b$ in the full algebra, $b\land p$ is an upper bound in the interval, so a least upper bound in the interval would be one in the full algebra. Hence an externally countably complete principal interval contains only finitely many standard cells.

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026. One researcher found the least-upper-bound argument and its application to newly available numbers; a second constructed the pure finite-support partition model. Two researchers independently checked both parts, and three more on the coordinating team reviewed the partition calculation, the passage between accessible Peano points and the arithmetic contradiction. The incompleteness step follows Goodsell's Theorem 11. Two further researchers independently obtained the argument for arbitrary infinite subfamilies.

## Paper references

- **Background: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — Theorem 9, pp. 19–21, and Theorem 11, pp. 24–26.
