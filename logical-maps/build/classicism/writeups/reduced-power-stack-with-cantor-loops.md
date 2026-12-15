# Reduced-power stack with Cantor loops

A model of C in which Finite Inextensibility, Finite Rigidity and Finite Weak Rigidity are
necessary, there are infinitely many individuals and infinitely many propositions, and Weakly
Inextensible Comprehension fails. So neither necessary Finite Inextensibility nor necessary Finite
Weak Rigidity, even with the Axiom of Infinity at $e$, implies Weakly Inextensible Comprehension.
Finite Weak Inextensibility fails too, so the model says nothing about whether it implies
Finitude ([[finite-weak-inextensibility-without-finitude]]).

Construction and proofs by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.
The model combines two earlier ones: [[reduced-power-stack]] (Claude Fable 5.2, prompted by Cian
Dorr, 11 December 2026), whose forecasts make the finiteness principles necessary, and the Cantor
loops of [[reduced-power-retraction-with-cantor-loops]] and
[[cantor-loops-with-reduced-returns-and-maximalist-exits]] (OpenAI Codex (GPT-6), prompted by
Daniel Kodsi, 27 November 2026), which remove an actual-world proposition. The argument for the
failure of Weakly Inextensible Comprehension is the one in the section "Finite weakly rigid bounds"
of the write-up of the latter. Nothing here has an independent checker or a Lean verification.

## The idea

The stack has Strong Actuality: the proposition $\alpha$ that is true in layer 0 and has nothing
else is a true atom, and $\lambda\bar z\, .\,\alpha\land X\bar z$ is a weakly inextensible relation
coextensive with $X$, for every $X$. So the stack has Weakly Inextensible Comprehension, as every
model of Actuality does. Here every stage has, besides its return and its entrances, a loop for
each element of the Cantor group $G$, and an entity is a locally constant function of the loop. A
true proposition is then true at every loop near zero, and can be cut down to a smaller clopen set
of loops, so no truth is an atom. The loops also act on propositions by translation, and a weakly
inextensible relation has to respect that action near zero, which the truth predicate does not.

The loops commute with the returns and the entrances. So the forecast arguments of the stack go
through loop by loop: their testers are the same at every loop, and the only new point is that a
tuple must be checked at each of its loop translates, one at a time.

## The structure

Write $\mathbb N^+$ for the nonempty finite sequences of natural numbers, and use the vocabulary of
the write-up of [[reduced-power-stack]]: broad trees, "almost all sequences", forecasts $[G]$,
layers $(E,[G])$, and for a set $A$ the set $\operatorname{St}(A)$ of *stacks* over $A$, the infinite
sequences of layers whose extensions and forecast values are subsets of $A$.

Let $G=\{0,1\}^{\mathbb N}$ with coordinatewise addition modulo two; $0$ is the zero sequence and
every element is its own inverse. For $k\in\mathbb N$ let $H_k$ be the clopen subgroup of the
$g$ whose first $k$ coordinates are $0$. A function on $G$ is *locally constant* when it is
constant on the cosets of some $H_k$; it then takes finitely many values.

The individuals are the natural numbers: $K_e:=\mathbb N$. For a relational type
$\tau=\sigma_1\cdots\sigma_k t$ let $A_\tau:=K_{\sigma_1}\times\cdots\times K_{\sigma_k}$ and

$$
K_\tau:=\operatorname{LC}\bigl(G,\operatorname{St}(A_\tau)\bigr),
$$

the locally constant functions from $G$ to stacks over $A_\tau$. This is a definition by recursion
on the type. Write $x(g)_m=(E^{x(g)}_m,[G^{x(g)}_m])$ for layer $m$ of the value of $x$ at $g$.

**Moves.** Three kinds of map act on every $K_\tau$, and on tuples place by place.

- The *loop* $g\in G$: $(gx)(g'):=x(g'+g)$. Loops fix individuals.
- The *return* $j$: $(jx)(g):=j(x(g))$, where $j$ removes layer 0 of a stack. The return fixes
  individuals.
- The *entrance* $h_n$: $(h_nx)(g):=h_n(x(g))$, where $h_n$ puts on top of a stack the layer
  $(G^{x(g)}_0(n),[G^{x(g)}_0{\restriction}n])$, as in the stack. Since $x$ takes finitely many
  values, $h_sx$ is defined for almost all sequences $s$. Entrances fix individuals.

Then $jh_nx=x$, $h_rh_sx=h_{s^\frown r}x$, $h_n$ is injective, and every loop commutes with $j$ and
with every $h_n$: $(h_n(gx))(g')=h_n(x(g'+g))=(g\,h_nx)(g')$. So every composite of moves is
$g\,h_sj^m$ for some loop $g$, some $m$ and some sequence $s$, and each $g$ is a bijection of every
$K_\tau$. A translate $gx$ is again locally constant, and $g\mapsto gx$ is a locally constant
function of $g$.

**Application.** For $F\in K_{\sigma\rho}$ and $x\in K_\sigma$,

$$
(F\cdot x)(g):=F(g)\star(gx),
$$

where $\star$ is the application of the stack: layer $m$ of $S\star y$ has extension
$\{\bar y:(j^my,\bar y)\in E^S_m\}$ and forecast $s\mapsto\{\bar y:(h_sj^my,\bar y)\in G^S_m(s)\}$.
So the value of $F$ at $g$ is consulted about the translate of the argument by $g$. $F\cdot x$ is
locally constant, since $F(g)$ and $gx$ are, and the identities

$$
g(F\cdot x)=(gF)\cdot(gx),\qquad j(F\cdot x)=(jF)\cdot(jx),\qquad h_n(F\cdot x)=(h_nF)\cdot(h_nx)
\tag{1}
$$

hold, the last for almost all $n$: the first because $(gF)(g')\star(g'gx)=F(g'+g)\star((g'+g)x)$,
the other two by the stack's identities (1) at each $g$, applied with the argument $gx$, and the
commutation of loops with $j$ and $h_n$.

**Truth.** A proposition $p\in K_t$ is *true* when $E^{p(0)}_0$ is nonempty. So $F\cdot x$ is true
iff $x\in E^{F(0)}_0$: the *actual extension* of $F$ is $E^{F(0)}_0$. For a proposition, layer $m$
of $p(g)$ has as truth value whether $j^mgp$ is true, and as forecast at $s$ whether
$h_sj^mgp$ is true.

**Denotations.** An assignment $v$ gives values to variables; moves act on it place by place.

- $[\![x]\!]^v:=v(x)$ and $[\![MN]\!]^v:=[\![M]\!]^v\cdot[\![N]\!]^v$.
- $[\![\lambda x^\sigma\, .\,M]\!]^v$, for $M$ of type $\rho=\bar\rho t$, is the function whose value
  at $g$ has the layers
  $$
  E_m:=\{(a,\bar y):\bar y\in E_0\bigl([\![M]\!]^{(j^mgv)[x:=a]}(0)\bigr)\},\qquad
  G_m(s):=\{(a,\bar y):\bar y\in E_0\bigl([\![M]\!]^{(h_sj^mgv)[x:=a]}(0)\bigr)\}.
  $$
  It is locally constant in $g$, since it depends on $g$ only through the translates by $g$ of
  the finitely many values $v$ gives to the free variables.
- The logical constants and the constants of the signature denote constant functions of uniform
  stacks: negation $u(\{p:p\text{ not true}\})$, conjunction $u(\{(p,q):p,q\text{ true}\})$, the
  universal quantifier at $\sigma$ $u(\{F:E^{F(0)}_0=K_\sigma\})$, identity at $\sigma$
  $u(\{(a,a)\})$, an individual name an individual, a relational name top. Here $u(C)$ is the stack
  each of whose layers is $(C,[s\mapsto C])$. A constant function of a uniform stack is fixed by
  every move.

## Why this is a model of C

**Transport.** For every term $M$ and assignment $v$:

$$
[\![M]\!]^{gv}=g[\![M]\!]^v,\qquad[\![M]\!]^{jv}=j[\![M]\!]^v,\qquad
[\![M]\!]^{h_sv}=h_s[\![M]\!]^v\ \text{ for almost all }s. \tag{2}
$$

By induction on $M$, using (1) for applications and the invariance of the constants. For an
abstract no hypothesis is needed: the value of $[\![\lambda x\, .\,M]\!]^{g'v}$ at $g$ is defined
from the assignments $j^mg\,g'v$ and $h_sj^mg\,g'v$, as is the value of $[\![\lambda x\, .\,M]\!]^v$
at $g+g'$; layer $m$ at $g$ of $[\![\lambda x\, .\,M]\!]^{jv}$ is defined from $j^mgjv=j^{m+1}gv$,
as is layer $m+1$ of $[\![\lambda x\, .\,M]\!]^v$ at $g$; and $[\![\lambda x\, .\,M]\!]^{h_nv}$ has
at $g$, in layer 0, the extension defined from $gh_nv=h_ngv$, which is $G_0(n)$ of the value of
$[\![\lambda x\, .\,M]\!]^v$ at $g$, and the forecast defined from $h_sh_ngv$, while its layer
$m\ge1$ is defined from $j^mgh_nv=j^{m-1}gv$.

**Truth conditions.** $\neg\varphi$ is true under $v$ iff $\varphi$ is not, $\varphi\land\psi$ iff
both are, $\forall x^\sigma\, .\,\varphi$ iff $\varphi$ is true under every $v[x:=a]$, $a\in K_\sigma$,
and $M=N$ iff $[\![M]\!]^v=[\![N]\!]^v$. These hold because truth of an application consults only
the actual extension, at $0$, and the translate by $0$ is the identity.

**β, η and C.** $[\![M[N/x]]\!]^v=[\![M]\!]^{v[x:=[\![N]\!]^v]}$ by induction on $M$, using (2) for
$N$ in the case of an abstract. Then $[\![\lambda x\, .\,M]\!]^v\cdot b=[\![M]\!]^{v[x:=b]}$: at
$g$, layer $m$ of the left side has extension
$\{\bar y:\bar y\in E_0([\![M]\!]^{(j^mgv)[x:=j^mgb]}(0))\}$, and
$(j^mgv)[x:=j^mgb]=j^mg(v[x:=b])$, so by (2) this is layer $m$ of the right side at $g$; the
forecasts are the same at almost all $s$. Likewise η. As for the stack, the formulas true under
every assignment then contain the theorems of H, and every instance of Logical Equivalence, since
the denotation of an abstract is computed from truth values of its body alone. So every theorem of
C is true.

## Necessity

**Lemma (necessity).** $\Box\varphi$ is true under $v$ iff, for every loop $g$ and every $m$,
$\varphi$ is true under $j^mgv$ and, for almost all $s$, under $h_sj^mgv$.

*Proof.* $\Box\varphi$ is $\varphi=\top$, true iff the value of $[\![\varphi]\!]^v$ at every $g$ is
the full stack. By (2) and the description of truth, layer $m$ of that value has truth value that
of $\varphi$ under $j^mgv$ and forecast that of $\varphi$ under $h_sj^mgv$. $\square$

Only one loop is needed: a loop after a return or an entrance is the same as one before it.

**Corollary (closed sentences).** A closed sentence has a denotation fixed by every move, so it is
constant in $g$ and has the same layers throughout: it is top or bottom, and necessary if true. So
No Contingency holds for every signature, the names denoting constant uniform entities.

**Corollary (order).** $p\le q$ iff $p(g)\le q(g)$ in the stack for every $g$. So the propositions
are the locally constant functions from $G$ to the stack's algebra $\prod_m(2\times\mathbb T)$.

**Lemma (finiteness).** A relation $X$ is [[finite-relations|finite]] iff its actual extension
$E^{X(0)}_0$ is finite. As for the stack: the numeral $\operatorname{Suc}^k\mathbf 0$ holds of $X$ iff
$X$ has exactly $k$ actual instances, and the entity whose actual extension is the set of numerals
shows that every finite cardinality is a numeral.

In particular the universal property of individuals and that of propositions are infinite, so the
Axiom of Infinity holds at $e$ and at $t$; both are closed, so both are necessary.

## Every inextensible relation is finite

Let $F$ be a relation with infinite actual extension $E$, with argument tuples $A$, and fix a
function $G$ representing the forecast of $F(0)$ in layer 0, so that the actual extension of $h_nF$
is $G(n)$. By the lemma on necessity (with $g=0$, $m=0$, $s=(n)$),
$\operatorname{Inextensible}(F)$ requires that $F$ is weakly inextensible and that $h_nF$ is
weakly inextensible for all but finitely many $n$.

*Case 1: $E\not\subseteq j[G(n)]$ for infinitely many $n$.* For such an $n$ take
$\bar a\in E\setminus j[G(n)]$ and let $T(g)$ be the stack that is full except that its layer 1 is
$(A\setminus\{g\bar a\},[s\mapsto A])$. $T$ is locally constant. For $\bar y\in G(n)$ and any $g$,
$T(g)\star g\bar y$ is full: its layer 1 asks whether $jg\bar y=gj\bar y$ differs from $g\bar a$, and
$j\bar y\ne\bar a$. So every instance of $h_nF$ necessarily satisfies $T$. But $h_nF\le T$ fails:
$jh_nF=F$ holds of $\bar a$ and $jT$ does not, its actual extension being $A\setminus\{\bar a\}$. So
$h_nF$ is not weakly inextensible, for infinitely many $n$.

*Case 2: $E\subseteq j[G(n)]$ for all $n$ outside a finite set $Z$.* Choose distinct
$\bar x_n\in E$ and $\bar b_n\in G(n)$ with $j\bar b_n=\bar x_n$, for $n\notin Z$. Let $X$ be the
constant function whose value is full except that its layer-0 forecast is
$H(s):=\{\bar y:j^{|s|-1}\bar y\ne\bar b_{s_1}\}$ for $s_1\notin Z$. For $\bar e\in E$ and a loop
$g$, the value of $X\cdot\bar e$ at $g$ has the layer-0 forecast
$s\mapsto[\,h_{s_1}g\bar e\ne\bar b_{s_1}]$, and $h_ng\bar e=\bar b_n$ implies
$g\bar e=jh_ng\bar e=\bar x_n$, which holds for at most one $n$. Every other layer is full. So
$\bar e$ necessarily satisfies $X$. But for $n\notin Z$, $h_nF$ holds of $\bar b_n$ and $h_nX$, whose
actual extension is $H(n)$, does not; so $F\le X$ fails, and $F$ is not weakly inextensible.

So an inextensible relation is finite, by the lemma on finiteness. Finite Inextensibility is a
closed sentence, so it is necessary, and so is Finite Rigidity, which it implies.

## Every weakly rigid relation is finite

Let $F$ be weakly persistent with infinite actual extension $E$ and layer-0 forecast $G$ at $0$, and
take distinct $\bar e_1,\bar e_2,\ldots\in E$. By weak persistence $F\cdot\bar e_k$ is top, so its
value at $0$ has a full forecast: $h_n\bar e_k\in G(n)$ for all $n$ from some $N_k$ on. Let $k(n)$
be the largest $k\le n$ with $N_1,\ldots,N_k\le n$, for $n\ge N_1$; it takes each value finitely
often. Put $\bar b_n:=h_n\bar e_{k(n)}\in G(n)$ and define $X$ from the $\bar b_n$ as in case 2.
For $\bar e\in E$ and a loop $g$, $h_ng\bar e=\bar b_n$ implies $g\bar e=\bar e_{k(n)}$, since $h_n$
is injective, and that holds for finitely many $n$. So $\bar e$ necessarily satisfies $X$, while
$F\le X$ fails as before. So a weakly rigid relation is finite. Finite Weak Rigidity is closed, so
it is necessary.

The loops cost nothing in these two arguments because the testers are constant in $g$ (or, in
case 1, translated by it) and the conditions are checked one loop at a time. A tuple may have
infinitely many translates, but for each one only finitely many indices are excluded.

## No weakly inextensible truth predicate

**Lemma.** If $Y$ is weakly inextensible with actual extension $E$, then $E$ is invariant under the
loops of some $H_k$.

*Proof.* Let $a\notin E$, and let $Z_a(g)$ be the full stack except that its layer-0 extension is
$A\setminus\{ga\}$. Since $g\mapsto ga$ is locally constant, $Z_a\in K_\tau$. For $e\in E$ and any
$g$, $Z_a(g)\star ge$ is full: its layer 0 asks whether $ge\ne ga$, which holds since $g$ is a
bijection. So every instance of $Y$ necessarily satisfies $Z_a$, and $Y\le Z_a$; in particular
$ga\notin E^{Y(g)}_0$. As $a\notin E$ was arbitrary, $E^{Y(g)}_0\subseteq g[E]$ for every $g$. $Y$
is locally constant, so $Y(g)=Y(0)$ for $g$ in some $H_k$, and then $E\subseteq g[E]$; applying this
to $g$ again, $g[E]\subseteq g[g[E]]=E$. $\square$

The actual extension of the truth predicate $\lambda p^t\, .\,p$ is the set $V$ of true
propositions, and $q\in g[V]$ iff $gq\in V$ iff $q(g)$ is true. Given $k$, take $g\in H_k$ with
$g\ne0$, a clopen set $C$ containing $0$ but not $g$, and the proposition $q$ that is top on $C$ and
bottom off it. Then $q$ is true and $gq$ is not, so $V$ is not $H_k$-invariant. By the lemma,
**no weakly inextensible relation is coextensive with $\lambda p\, .\,p$**, and Weakly Inextensible
Comprehension fails.

By contrast, let $w$ have at every loop the stack with layer-0 truth value 1 and every other entry 0.
Then $\lambda p\, .\,w$ holds of every proposition. If $Z$ necessarily holds of every proposition,
then for each $g$ the layer-0 extension of $Z(g)$ contains $gp$ for every $p$, so it is everything,
and $\lambda p\, .\,w\le Z$, since $w$ is nonzero only in the layer-0 truth values. So
$\lambda p\, .\,w$ is weakly inextensible with an infinite extension, and **Finite Weak
Inextensibility fails**. (So does Inextensible Comprehension: necessary Finite Inextensibility and
the Axiom of Infinity refute it.)

## Propositions

*Atomlessness.* If $p$ is possible, it is not bottom, so $p(g)\neq\bot$ for $g$ in some coset
$g_0+H_k$ on which $p$ is constant. Let $q$ agree with $p$ on $g_0+H_{k+1}$ and be bottom
elsewhere. Then $q$ is possible, $q\le p$ and $q\ne p$. In particular Actuality fails.

*Countable Boolean Completeness fails at $t$.* For $n\ge1$ let $q_n$ be top on the clopen set of
loops whose first coordinate $1$ is at place $2n$, and bottom elsewhere. An upper bound $z$ is top
at those loops; it is constant on some $H_m$, which contains such loops for large $n$, so $z$ is top
on $H_m$. Let $z'$ be bottom on the clopen set of loops whose first $1$ is at the place $2m+1$, and
agree with $z$ elsewhere. Then $z'$ is an upper bound of the $q_n$ and $z\not\le z'$. So the $q_n$
have no least upper bound. The property with actual extension $\{q_n:n\ge1\}$ is countable
relative to $t$, by the relation whose actual extension pairs $q_n$ with the $n$th numeral.

*Transversal Choice.* Every set of tuples is the actual extension of some entity, for instance a
constant one, so a transversal of an equivalence relation exists by the axiom of choice.

## What is not settled here

Weakly Inextensible Comprehension is a closed sentence, so it is necessarily false here. The Barcan formulas beyond what the map derives, the
modal logic of $\Box$ (.2 and McKinsey, which the stack settles), Intensional Choice and the
signature principles other than No Contingency are not examined.

## Truths that are not ND-necessary

Let $w$ be as above: at every loop, layer-0 truth value 1 and everything else 0. It is true. For any
true $q$ and any $n$ at which $h_nq$ is defined, $(h_nq)(0)=h_n(q(0))$ has as layer 1 the layer 0 of
$q(0)$, with truth value 1, so $h_nq\ne\bot$ and $\Diamond q$ is true under the entrance $h_n$. But
$(h_nw)(0)$ has layer-0 truth value the forecast of $w(0)$ at $n$, which is 0, so $w$ is false
there. By the lemma on necessity $\Box(\Diamond q\to w)$ is false, for every true $q$. So $w$ is not
ND-necessary ($\Box_{\ne}w:=\exists q\, .\,q\land\Box(\Diamond q\to w)$), and Truths are ND-necessary
fails; so does Everything Entails Its ND-Necessity, which implies it.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C; §§3.4–3.5, pp. 55–61, action models
