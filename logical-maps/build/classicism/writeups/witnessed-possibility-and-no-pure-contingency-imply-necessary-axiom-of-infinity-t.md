# Witnessed Possibility and No Pure Contingency imply the necessary Axiom of Infinity at type $t$

Necessarily, for every internal finite number $n$ and either truth value, some proposition with that truth value can change its truth value exactly $n$ times in succession. This implies the necessary Axiom of Infinity at type $t$: necessarily, no finite cardinality counts all propositions. It also answers the question whether Converse Witnessed Possibility and Possibly Witnessed Possibility entail necessary Potential Infinity at type $t$. Work in C, with the map's standing assumption of at least one relational signature constant. The proof is by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026.

The proof internalizes [the proof of the Infinity Schema from Witnessed Possibility](witnessed-possibility-implies-infinity-schema-t.html), which inducts in the metalanguage on the number $j$ of changes, using a separate formula $E_j$ for each $j$. Here a single higher-order formula iterates the two modal tests for every internal number $n$, possibly nonstandard (§2), and the induction is internal. Its step needs a counterexample $h$ that necessarily fits every counterexample; No Pure Contingency supplies one, using the weak inextensibility of bounded initial segments of the realized numbers (§1). All inductions below are along the impredicative definition of finite cardinality.

## 1. Bounded initial segments

Write $N(n)$ for $n\in\mathbb N_t$, $S$ for the Frege successor, and $R(n)$, *$n$ is realized*, for $\exists X.\,nX$. Say $a$ *fits* $b$, written $a\preceq b$, when $\exists X,Y.\,bX\land aY\land Y\subseteq X$, where $Y\subseteq X$ is $\forall u.\,Yu\to Xu$. We use the arithmetic facts in Background [Cardinality, arithmetic and analysis](https://github.com/zwlgzwlg/Logical-Maps/blob/4bb9287187ed7cb09567eb3a6302cb896c986ec4/logical-maps/topics/classicism/background/arithmetic.md#L229): finite cardinalities respect coextension; numbers are necessarily numbers; a member can be added to or removed from a finite property according to the successor equations; no proper subproperty of a finite property has its count; and two finite numbers that could count the same property are identical.

For $N(n)$ put $C_n(k):=N(k)\land R(k)\land\neg(n\preceq k)$, the realized numbers that $n$ does not fit. Then

$$C_0(k)\leftrightarrow\bot,\qquad C_{Sn}(k)\leftrightarrow C_n(k)\lor(k=n\land R(n)).$$

* $0$ fits every realized $k$: take $Y$ empty.
* If $Sn$ fits $k$, so does $n$: remove a member from the smaller property.
* If $n$ fits $k$ but $Sn$ does not, then $k=n$. For let $nY$, $kX$ and $Y\subseteq X$. A member of $X$ outside $Y$ would make $Sn$ fit $k$, by addition. So $X$ and $Y$ are coextensive, and $n$ and $k$ count the same property.
* $Sn$ does not fit $n$: removing a member from the smaller property would give a proper subproperty of an $n$-counted property, itself counted by $n$.

Since numbers are necessarily numbers, these recursions hold necessarily.

**Lemma 1.** If $N(n)$ and $R(n)$, then $C_n$ is weakly inextensible: if every member of $C_n$ necessarily has a property $Y$, then necessarily every member of $C_n$ has $Y$.

*Proof.* Induct on $n$, with $R(n)$ as an antecedent in the induction predicate. $C_0$ is necessarily empty. For the step, $R(Sn)$ gives $R(n)$, so the induction hypothesis applies to $C_n$, and $C_{Sn}$ is necessarily the union of $C_n$ and the predicate $k=n\land R(n)$. The latter is weakly inextensible: its present member is $n$, and it can have no other member, even if $n$ ceases to be realized. A union of two weakly inextensible predicates is weakly inextensible: apply both to the same $Y$. $\square$

Now let $H$ be a predicate of realized finite numbers, defined by a formula, and put

$$M_H:=\exists h.\,H(h)\land\Box\forall m.\,\bigl(H(m)\to h\preceq m\bigr).$$

If some number satisfies $H$, then $\Diamond M_H$. When $H$ is pure and has no parameters, $M_H$ is a pure sentence.

First, a least-element principle: if $R(n)$ and a predicate holds of $n$ or of some member of $C_n$, then it holds of some such $m$ with $R(m)$ and no member of $C_m$ satisfying it. Induct on $n$. At zero take $m=0$. At a realized $Sn$, use the induction hypothesis if the predicate meets $C_{Sn}=C_n\cup\{n\}$, and otherwise take $m=Sn$.

Now suppose $H(n)$, and apply this to $P(k):=\Diamond H(k)$. It gives a realized $m$ with $\Diamond H(m)$ such that every member of $C_m$ necessarily fails $H$. Lemma 1 gives $\Box\forall k.\,\bigl(C_m(k)\to\neg H(k)\bigr)$, which by 4 is still necessary given $H(m)$. Necessarily, every number satisfying $H$ is finite and realized, so it is fitted by $m$ unless it is in $C_m$. Hence possibly $H(m)$ and necessarily $m$ fits every number satisfying $H$; that is, $\Diamond M_H$.

## 2. Iterating the modal tests

Write $p_1:=p$ and $p_0:=\neg p$, so that $p$ has truth value $b$ when $p_b$. Code a pair of propositions $(z_0,z_1)$ as the entity $\lambda x^t.\,(x=\bot\land z_0)\lor(x=\top\land z_1)$ of type $tt$, which takes the value $z_0$ at $\bot$ and $z_1$ at $\top$, as these are necessarily distinct. Set

$$z^0(p)=(p_0,p_1),\qquad f_p(z)_b=p_b\land\Diamond z_{1-b},$$

so that $j$ applications of $f_p$ to $z^0(p)$ give $(A_j^0(p),A_j^1(p))$ in the notation of the schema write-up.

Let $O_p(n,z)$ say that every relation between cardinalities and entities of type $tt$ which holds of $(0,z^0(p))$ and is closed under $(k,y)\mapsto(Sk,f_p(y))$ holds of $(n,z)$. This is one impredicative formula at a fixed type. It satisfies the base and step laws, and $O_p(n,z)$ implies $N(n)$. It also satisfies inversion: every pair in $O_p$ is the base or the image of a pair in $O_p$, since the relation holding of just these pairs contains the base and is closed under the step, so it contains $O_p$.

**Lemma 2.** For each finite $n$ there is $z$ with $\Box O_p(n,z)$. If $R(n)$, then only one $z$ satisfies $O_p(n,z)$.

*Proof.* Existence, by induction on $n$: take the base pair, and the image of the pair for $n$, using the necessitated base and step laws, which are necessitations of theorems of C with $p$ universally closed. Uniqueness, by induction on $n$ with $R(n)$ as an antecedent. By inversion a pair at $0$ is the base, since $0$ is not a successor. A pair at a realized $Sn$ is the image of a pair in $O_p$ at some $k$ with $Sk=Sn$. Removing a member from a property counted by $Sn$ gives a property counted by both $k$ and $n$, so $k=n$; and $n$ is realized. By the induction hypothesis the pair at $n$ is unique, so its image is too. $\square$

For realized $n$, write $(A_n^0(p),A_n^1(p))$ for this pair and put $L_n:=A_n^0\lor A_n^1$. Define $A_{n+1}$ and $A_{n+2}$ by one and two applications of $f_p$ to it, without assuming that the successors are realized; when they are, these agree with their pairs by Lemma 2. Set $E_n^b:=A_n^b\land\neg A_{n+1}^b$ and $E_n:=E_n^0\lor E_n^1$, and say that $p$ has *rank* $n$ when $E_n(p)$. (By part 1 of §3, $E_n^b=A_n^b\land\neg L_{n+1}$, as in the schema write-up.)

In a formula, $E_n(p)$ abbreviates the claim that some $z$ with $O_p(n,z)$ satisfies the corresponding Boolean expression in its entries, and similarly for $A_n^b(p)$ and $L_n(p)$. Choose $z$ as in Lemma 2, with $\Box O_p(n,z)$. Then wherever $n$ is still realized, $z$ is still the unique pair at $n$; so these are the same propositions there as here.

## 3. The alternation layers

Fix $p$ and omit it. For realized $n$ the following hold. Parts 1–3 are internal versions of facts 1–3 of the schema write-up.

1. $A_n^b\le p_b$ and $A_{n+1}^b\le A_n^b$: at zero by the conjunct $p_b$ of $f_p(z^0)_b$, and at the step since $f_p$ is monotone. Hence $E_n=L_n\land\neg L_{n+1}$.
2. $\Diamond L_n=L_n$, and likewise $\Diamond L_{n+1}=L_{n+1}$. Trivially $L_0=\top$. If $\Diamond A_{n+1}^b$, then $\Diamond A_n^{1-b}$ by 4 and $\Diamond A_n^b$ by part 1; so whichever truth value $p$ has, the corresponding disjunct of $L_{n+1}$ holds. The reverse inclusion is T.
3. $E_{n+1}^b\le\Diamond E_n^{1-b}$. The conjunct $A_{n+1}^b$ gives $\Diamond A_n^{1-b}$. The conjunct $\neg A_{n+2}^b$ and the truth value $b$ give $\neg\Diamond A_{n+1}^{1-b}$. So $A_n^{1-b}$ necessarily implies $E_n^{1-b}$, and $\Diamond E_n^{1-b}$ follows. (This is where $A_{n+2}$ is needed.)
4. If $h\preceq m$, then $L_m\le L_h$ and $E_m\le\Diamond E_h$. Induct on $m$, for all $h$. A finite number fitting $0$ counts the empty property, so is $0$. If $m=h$, use T. If $m=Sk\ne h$, let $hY$, $SkX$ and $Y\subseteq X$; then $Y$ is a proper subproperty of $X$, and removing a member of $X$ outside $Y$ gives $h\preceq k$. The induction hypothesis with parts 1 and 3 and axiom 4 gives $L_{Sk}\le L_k\le L_h$ and $E_{Sk}\le\Diamond E_k\le\Diamond E_h$. Moreover, if $h\preceq m$ and $h\ne m$, let $hY$, $mX$ and $Y\subseteq X$; adding to $Y$ a member of $X$ outside it (there is one, as $h\ne m$) gives $Sh\preceq m$, so $L_m\le L_{h+1}$.
5. If $E_n\ne\bot$, then $R(Sn)$: indeed some property counted by $Sn$ holds only of propositions above $L_n$. At zero take $\{L_0\}$. For the step, $E_{n+1}\ne\bot$ gives $E_n\ne\bot$ by part 3, and so $L_{n+1}<L_n$ by part 1. So the property given by the induction hypothesis omits $L_{n+1}$; adding it gives a property counted by $SSn$ all of whose members are above $L_{n+1}$.

## 4. A recoloring that adds one alternation

Fix a proposition $c$ and a realized $h$, and put $q:=L_{h+1}(c)$. Suppose that $q$ is true and that $\Diamond E_h^d(c)$ for a truth value $d$. Let $p'$ be $c$ altered to have truth value $1-d$ wherever $q$ holds: $p':=\neg q\land c$ if $d=1$ and $p':=q\lor c$ if $d=0$. Then $p'$ has rank $Sh$, and $Sh$ is realized.

This is the induction step of the schema write-up, with $p'$ for $r$, but $p'$ and $c$ are now compared in the Boolean algebra. By part 2, $\neg q\le\Box\neg q$. So if $x\land\neg q=y\land\neg q$, then $\Diamond x\land\neg q=\Diamond y\land\neg q$. The base pairs of $p'$ and $c$ agree on $\neg q$, and so, by induction on realized $n$ with $q$ fixed, do their pairs at every realized $n$, in particular at $h$, and then at $h+1$ and $h+2$ by one and two more applications of $f$.

* $A_{h+1}^d(p')=\bot$. On $q$, $p'$ has truth value $1-d$, and $A_{h+1}^d(p')\le p'_d$. On $\neg q$, $A_{h+1}^d(p')$ agrees with $A_{h+1}^d(c)$, which implies $L_{h+1}(c)=q$. Hence also $A_{h+2}^{1-d}(p')=\bot$.
* $A_{h+1}^{1-d}(p')$ is true. By part 1, $E_h^d(c)\le\neg q$, so $E_h^d(c)\le A_h^d(p')$, and $\Diamond E_h^d(c)$ gives $\Diamond A_h^d(p')$. Since $q$ is true, $p'$ has truth value $1-d$.

So $E_{h+1}^{1-d}(p')$ is true. In particular $E_{h+1}(p')\ne\bot$, so $E_h(p')\ne\bot$ by part 3, and part 5 gives $R(Sh)$. By Lemma 2 the pair computed for $h+1$ is then the unique pair at $Sh$, so $p'$ has rank $Sh$.

## 5. Every number is a rank

Let $P(n)$ be $N(n)\land R(n)\land\exists p.\,E_n(p)$: some proposition has rank $n$. Put $H(n):=P(n)\land\neg P(Sn)$, and suppose for a contradiction that some number satisfies $H$.

*Choosing $h$.* By §1, $\Diamond M_H$. This is a fixed pure sentence, so No Pure Contingency, applied to its negation, gives $M_H$. Fix a witness $h$: then $H(h)$, and necessarily $h$ fits every number satisfying $H$.

*One constant with both truth values.* For each $b$ let $F_b(p)$ say $\exists m.\,H(m)\land E_m^b(p)$. Since $P(h)$, some proposition has rank $h$. Its negation also has rank $h$, with the opposite truth value, as is seen by interchanging the entries of the base pair throughout the iteration. So both $F_b$ have witnesses. As in the schema write-up, take a relational signature constant $C$ and put $c=\forall\bar u.\,C(\bar u)$, or $c=C$ if $C$ has type $t$; each proposition $p$ is the universal closure of $\lambda\bar u.\,p$, the argument types being nonempty. Witnessed Possibility, applied to the two pure formulas $F_b(\forall\bar u.\,x(\bar u))$ with just $x$ free, gives $\Diamond F_0(c)$ and $\Diamond F_1(c)$ for the **same** $c$.

*Finding $d$.* Put $q:=L_{h+1}(c)$. Take a point where $F_b(c)$, with $m$ such that $H(m)$ and $E_m^b(c)$. There $h\preceq m$, so $h$ is realized, and by §2 $L_{h+1}(c)$ and $E_h^d(c)$ are the same propositions there as here.

* If $m\ne h$ at either of the two points, part 4 there gives $L_m\le L_{h+1}$ and $E_m\le\Diamond E_h$, so $q$ and $\Diamond E_h(c)$ hold there. So here $\Diamond q$, hence $q$ by part 2, and $\Diamond E_h(c)$ by 4, hence $\Diamond E_h^d(c)$ for some $d$.
* If $m=h$ at both points, then here $\Diamond E_h^0(c)$ and $\Diamond E_h^1(c)$. Let $d$ be the truth value $c$ lacks. Then $\Diamond A_h^d(c)$ and $c$'s truth value $1-d$ give $A_{h+1}^{1-d}(c)$, so $q$, and $\Diamond E_h^d(c)$.

Either way §4 gives a proposition of rank $Sh$, so $P(Sh)$, contrary to $H(h)$.

So no number satisfies $H$, and $P$ is closed under successor. $\top$ has rank $0$, so $P(0)$, and induction gives $P(n)$ for every finite $n$; by complementation, with either truth value. This universal claim is a pure sentence, so No Pure Contingency makes it necessary.

The ranks also give one injection $n\mapsto\lambda p.\,E_n(p)$, expressed by a single relation, from the internal numbers into type $tt$. Since all numbers are realized, the Peano conditions and induction give the usual comparison by addition. If $m=n+Sk$, induction on $k$ gives $L_m(p)\le L_{n+1}(p)$, so no proposition has both ranks $m$ and $n$, while each rank has an instance.

Finally, wherever every number is the rank of a proposition, no finite cardinality $a$ counts the universal property of propositions. By $P(Sa)$ some property is counted by $Sa$; removing one member would leave a proper subproperty of the universal property, also counted by $a$. Since the rank claim is necessary, this proves the necessary Axiom of Infinity at type $t$. The argument uses two fixed instances of Witnessed Possibility and two instances of No Pure Contingency, at pure sentences.

## Relational types and the individual type

The infinity conclusion also holds necessarily at every relational type $\tau=\bar\sigma t$. Fix a tuple $\bar a$ of arguments. Evaluation $Y\mapsto Y(\bar a)$ maps the entities of type $\tau$ onto the propositions, since $\lambda\bar x.\,p$ maps to $p$. A property of $\tau$-entities with a finite count has an image under evaluation with a finite count at $t$. To prove this, induct on the count. At a successor, remove one member; the image of the remainder has a finite count by induction. If the removed member's value is already in that image the count is unchanged, and otherwise the addition lemma gives its successor. The image of the universal property at $\tau$ is the universal property of propositions, so a finite count at $\tau$ would give a finite count of all propositions, which the theorem necessarily excludes. At type $e$ there is a recorded counterexample: the [full free-monoid model with one individual](full-free-monoid-glued-constants-singleton.html) satisfies Logical Necessity, hence both premises, and has a single individual.

## Paper references

- **Background: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — §4, Definitions 3–5 and 8, pp. 11–13, 19. Frege cardinalities and the numbers defined by induction.
- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, n. 57, p. 38. Witnessed Possibility and the side conditions at constants of the fixed signature.
