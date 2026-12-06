# Witnessed Possibility and finite numbers of propositions

**Witnessed Possibility implies the Infinity Schema at type $t$.** Every fixed finite lower bound on the number of distinct propositions follows.

## Arbitrarily many propositions

The following recursion in the metalanguage defines, for each ordinary integer $j\ge0$ and each $b\in\{0,1\}$, closed terms $A_j^b$, $L_j$, $E_j^b$ and $E_j$ of type $tt$:

$$
 A_0^1:=\lambda p.\,p,\qquad A_{j+1}^1:=\lambda p.\,p\land\Diamond A_j^0(p),\qquad
 A_0^0:=\lambda p.\,\neg p,\qquad A_{j+1}^0:=\lambda p.\,\neg p\land\Diamond A_j^1(p),
$$
$$
 L_j:=\lambda p.\,A_j^0(p)\lor A_j^1(p),
$$
$$
 E_j^b:=\lambda p.\,A_j^b(p)\land\neg L_{j+1}(p),\qquad E_j:=\lambda p.\,E_j^0(p)\lor E_j^1(p).
$$

Say that $p$ has *truth value* $1$ if $p$ is true and $0$ if it is false. Read $A_j^1(p)$ as saying that $p$ is true and its truth value could then change $j$ times in succession: possibly $p$ is false, and then possibly true again, and so on. $A_j^0(p)$ says the same starting from falsity. So $L_j(p)$ says that $p$'s truth value could change $j$ times in succession, and $E_j(p)$ that $j$ is the largest such number; $E_j^b(p)$ adds that $p$ has truth value $b$. Say that $p$ has *rank* $j$ when $E_j(p)$.

For each fixed $j$ and $b$, the following are theorems of C.

1. $A_{j+1}^b\le A_j^b$, by induction on $j$; hence $L_{j+1}\le L_j$.
2. $\Diamond L_j(p)\to L_j(p)$, and so $\neg L_j(p)\to\Box\neg L_j(p)$. For $j=0$ this is trivial. For $j>0$, suppose $\Diamond A_j^b(p)$. If $p$ has truth value $b$, then $\Diamond A_{j-1}^{1-b}(p)$ by 4, so $A_j^b(p)$. Otherwise $A_{j+1}^{1-b}(p)$, so $L_j(p)$ by fact 1.
3. $E_{j+1}^b\le\Diamond E_j^{1-b}$. Suppose $E_{j+1}^b(p)$. Since $p$ has truth value $b$ and $\neg A_{j+2}^b(p)$, $A_{j+1}^{1-b}(p)$ is impossible; and $A_{j+1}^b(p)$ fails whenever $p$ has truth value $1-b$. So $A_j^{1-b}(p)$ necessarily implies $E_j^{1-b}(p)$, and $\Diamond A_j^{1-b}(p)$ gives $\Diamond E_j^{1-b}(p)$.

Section 3 of [the write-up for Witnessed Possibility with No Pure Contingency](witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t.html) proves internal versions of these facts.

We show by induction on $j$, in the metalanguage, that for each $b$ some proposition has rank $j$ and truth value $b$, that is, $E_j^b(r)$ for some $r$. For $j=0$ take $\top$ and $\bot$.

For the step, take a relational signature constant $C$ and put $c=\forall\bar x.\,C(\bar x)$ (or $c=C$ if $C$ has type $t$). Every proposition $r$ is $\forall\bar x.\,X(\bar x)$ for $X=\lambda\bar x.\,r$. So, by the induction hypothesis, for each $b$ the pure formula $E_j^b(\forall\bar x.\,X(\bar x))$ has a witness $X$, and Witnessed Possibility gives $\Diamond E_j^0(c)$ and $\Diamond E_j^1(c)$, for the same $c$. Let $q:=L_{j+1}(c)$. Then $q$ is true: if $c$ is true, $\Diamond E_j^0(c)$ gives $\Diamond A_j^0(c)$ and hence $A_{j+1}^1(c)$; if $c$ is false, $\Diamond E_j^1(c)$ gives $A_{j+1}^0(c)$ likewise.

Now fix $d\in\{0,1\}$, and let $r$ be $c$ altered to have truth value $1-d$ wherever $q$ holds: $r:=\neg q\land c$ if $d=1$ and $r:=q\lor c$ if $d=0$. So $q$ implies that $r$ has truth value $1-d$, and $\neg q$ implies $r\leftrightarrow c$. We show $E_{j+1}^{1-d}(r)$; doing this for both values of $d$ completes the induction step.

* **$\neg q$ implies $r=c$.** By fact 2, $\neg q$ implies $\Box\neg q$, hence $\Box(r\leftrightarrow c)$, and in C necessarily equivalent propositions are identical. This is a theorem of C, so it holds necessarily.
* **$L_{j+1}(r)$.** Possibly $E_j^d(c)$. As $E_j^d(c)$ implies $\neg L_{j+1}(c)$, that is $\neg q$, it implies $r=c$ and so $E_j^d(r)$. Hence $\Diamond A_j^d(r)$. Since $q$ is true, $r$ has truth value $1-d$, so $A_{j+1}^{1-d}(r)$.
* **$\neg L_{j+2}(r)$.** Since $r$ has truth value $1-d$, it suffices to refute $A_{j+2}^{1-d}(r)$, that is, to show $A_{j+1}^d(r)$ impossible. Necessarily, if $A_{j+1}^d(r)$, then $r$ has truth value $d$, so $\neg q$, so $r=c$ and $A_{j+1}^d(c)$; but that implies $L_{j+1}(c)$, which is $q$.

Finally, take a proposition $r$ of rank $j$, say with $E_j^b(r)$. By fact 3 and axiom 4, each of $E_0(r),\ldots,E_j(r)$ is possible. They are pairwise incompatible: $E_i\le L_i\land\neg L_{i+1}$, and for $i<k$ fact 1 gives $L_k\le L_{i+1}$. So they are $j+1$ distinct propositions. As $j$ was arbitrary, every instance of the Infinity Schema holds.

With No Pure Contingency as a further premise, the argument can be internalized, replacing the induction on $j$ by an induction on the internal numbers. This gives the necessary Axiom of Infinity at type $t$ ([Witnessed Possibility with No Pure Contingency](witnessed-possibility-and-no-pure-contingency-imply-necessary-axiom-of-infinity-t.html)).

## The schema cannot be strengthened to internal infinity

Even Possibly Witnessed Possibility is consistent with its being necessary that there are only finitely many propositions, so that the Axiom of Infinity, Possible Infinity and Potential Infinity at type $t$ all fail. The countermodel is
[[ultraproduct-finite-binary-trees|the Henkin ultraproduct of finite binary trees with named witnesses]]. Its root still has arbitrarily many externally distinct propositions, as the result requires, while its internal count is nonstandard.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §2.5, n. 57, p. 38. Signature side conditions for Witnessed Possibility.
