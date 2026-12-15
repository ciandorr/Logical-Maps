# Reduced-power stack

A model of C in which Finite Inextensibility, Finite Rigidity and Finite Weak Rigidity are
necessary although there are infinitely many propositions. Construction and proofs by Claude Fable
5.2 (Anthropic), prompted by Cian Dorr, 11 December 2026, in answer to his question how one might
get necessary Finite Rigidity without Finitude. It starts from the reduced-power retraction of
OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026
([[reduced-power-retraction]]). Nothing here has an independent checker or a Lean verification.

## The idea

In [[reduced-power-retraction]] there are two kinds of stage. A root entity has an actual
extension and a *forecast*, the germ of a sequence of extensions at the sites it can enter. A
site entity has an actual extension and a *memory*, the root entity it returns to. Finite
Rigidity holds at a root: an infinite extension always picks up new members at an entrance, and
a tester can leave them out one index at a time. It fails at a site, which has a memory but no
forecast: all the site entities with one memory form an infinite rigid class
([[vanishing-actuality-and-finite-rigidity-imply-finitude]]).

Here every stage has both. An entity is a stack of layers. The top layer is its present: an
extension and a forecast. The layers below are its memory: what it is after one return, after
two, and so on, each again with an extension and a forecast. A return takes the top layer off.
An entrance puts a new layer on top, read from the old top layer's forecast.

## Sequences and forecasts

The *entrance indices* are the natural numbers. Write $\mathbb N^{<\omega}$ for the finite
sequences of indices, $\mathbb N^+$ for the nonempty ones, $s^\frown r$ for concatenation, $|s|$
for length, and $s{\restriction}k$ for the first $k$ terms of $s$.

A *broad tree* is a set $S\subseteq\mathbb N^{<\omega}$ that contains the empty sequence, contains
every initial segment of each of its members, and contains $s^\frown n$ for all but finitely many
$n$ whenever it contains $s$. A condition holds *for almost all sequences* when it holds of every
nonempty member of some broad tree. The intersection of two broad trees is a broad tree, so
finitely many conditions that each hold for almost all sequences hold together for almost all
sequences. For sequences of length one this is "for all but finitely many indices".

There is one individual, $K_e=\{*\}$. Let $\tau=\sigma_1\cdots\sigma_k t$ be a relational type
($k\ge0$) and $A_\tau:=K_{\sigma_1}\times\cdots\times K_{\sigma_k}$ its set of argument tuples, a
one-element set when $k=0$.

- A *forecast* at $\tau$ is a function $G:\mathbb N^+\to\mathcal P(A_\tau)$, and two forecasts are
  identified when $G(s)=G'(s)$ for almost all $s$. Write $[G]$ for the class and
  $G{\restriction}s$ for the forecast $r\mapsto G(s^\frown r)$.
- A *layer* at $\tau$ is a pair $(E,[G])$ of an extension $E\subseteq A_\tau$ and a forecast.
- An *entity* of type $\tau$ is an infinite sequence of layers $x=(x_0,x_1,x_2,\ldots)$,
  $x_m=(E^x_m,[G^x_m])$. $K_\tau$ is the set of them.

This defines $K_\tau$ by recursion on the type. At type $t$ an extension is a truth value, so a
proposition is a sequence of pairs of a truth value and a forecast of truth values:

| layer | extension | forecast |
| --- | --- | --- |
| 0 | is $p$ true now? | is $p$ true after entering along $s$? |
| 1 | is $p$ true after one return? | … after one return and then entering along $s$? |
| $m$ | … after $m$ returns? | … after $m$ returns and then entering along $s$? |

Nothing connects the entries: any such table, with the forecasts taken up to almost all
sequences, is a proposition.

A forecast is in effect the germ of a sequence of layers. For all but finitely many $n$ it gives
the layer $(G(n),[G{\restriction}n])$, and two forecasts are the same when these layers agree for
all but finitely many $n$, the forecasts inside them being compared in the same way.

## The return and the entrances

The *return* $j:K_\tau\to K_\tau$ removes the top layer: $(jx)_m:=x_{m+1}$.

An *entrance at index $n$* puts a new layer on top, taken from the forecast of the old top layer:

$$
h_n x:=\bigl((G^x_0(n),[G^x_0{\restriction}n]),\;x_0,\;x_1,\;\ldots\bigr).
$$

For a sequence $s=(n_1,\ldots,n_k)$ put $h_s:=h_{n_k}\cdots h_{n_1}$, so that the layers of
$h_s x$ are

$$
(G^x_0(s),[G^x_0{\restriction}s]),\;\ldots,\;(G^x_0(s{\restriction}1),[G^x_0{\restriction}(s{\restriction}1)]),\;x_0,\;x_1,\;\ldots
$$

Both maps are the identity on the individual and act on tuples and on assignments of values to
variables place by place.

$h_s x$ depends on the function chosen to represent the forecast of $x_0$, but two choices agree
on a broad tree $S$, and for $s\in S$ they give the same $h_s x$: every initial segment of $s$ is
in $S$, and the two functions agree almost everywhere beyond it. So $s\mapsto h_s x$ is defined
for almost all $s$. This is the sense in which no single index is an entrance. The facts used
throughout are

$$
j\,h_n x=x,\qquad h_r\,h_s x=h_{s^\frown r}x,\qquad\text{$h_n$ is injective.}
$$

So every composite of returns and entrances is $h_s j^m$ for some $m$ and $s$: first $m$ returns,
then the entrances of $s$.

## Application and truth

For $F\in K_{\sigma\rho}$, $\rho=\bar\rho t$, and $x\in K_\sigma$, the entity $F\cdot x\in K_\rho$
has the layers

$$
E^{F\cdot x}_m:=\{\bar y:(j^m x,\bar y)\in E^F_m\},\qquad
G^{F\cdot x}_m(s):=\{\bar y:(h_s\,j^m x,\bar y)\in G^F_m(s)\}.
$$

So layer $m$ of $F$ is consulted about what $x$ is after $m$ returns, and its forecast at $s$ about
what $x$ is after $m$ returns and the entrances of $s$. The forecast is well defined: it is
defined for almost all $s$, and other representatives change it only off a broad tree.

A proposition is *true* when the extension of its layer 0 is nonempty. The *full* layer at $\tau$
is $(A_\tau,[s\mapsto A_\tau])$; $\top_\tau$ has every layer full, and $\bot_\tau$ has every
extension and every forecast value empty. More generally a *uniform* entity $u(C)$,
$C\subseteq A_\tau$, has every layer equal to $(C,[s\mapsto C])$; then $j\,u(C)=u(C)$ and
$h_s u(C)=u(C)$.

Directly from the definitions, for all $n$ at which the right-hand sides are defined,

$$
j(F\cdot x)=(jF)\cdot(jx),\qquad h_n(F\cdot x)=(h_nF)\cdot(h_n x). \tag{1}
$$

For the second: layer 0 of $(h_nF)\cdot(h_nx)$ has extension
$\{\bar y:(h_nx,\bar y)\in G^F_0(n)\}=G^{F\cdot x}_0(n)$ and forecast
$s\mapsto\{\bar y:(h_sh_nx,\bar y)\in G^F_0(n^\frown s)\}=G^{F\cdot x}_0{\restriction}n$; and for
$m\ge1$, $(h_nF)_m=F_{m-1}$ and $j^mh_nx=j^{m-1}x$.

## How this relates to the reduced-power retractions

A root entity of [[reduced-power-retraction]] is a single layer whose forecast looks one step
ahead. A site entity is two layers, a top layer with an extension and no forecast, and under it a
root entity. The entrance and the return are the maps $h_n$ and $j$ above. The stack model drops
the two restrictions: every layer has a forecast, and there are layers all the way down.

Two points explain the shape of the definition.

*Why a forecast looks more than one step ahead.* After an entrance the new top layer needs a
forecast of its own, and it cannot be supplied by a rule. The property of being identical to $b$
must be sent by $h_n$ to the property of being identical to $h_nb$, whose forecast at $s$ is the
singleton of $h_sh_nb$; so the forecast of the first property has to say what happens along
$n^\frown s$.

*Why there is no last kind of stage.* A stage whose entities have a free actual extension that
every onward arrow forgets has Vanishing Actuality, and so cannot have Finite Rigidity together
with an infinite type ([[vanishing-actuality-and-finite-rigidity-imply-finitude]]). In a finite
hierarchy of roots, sites, sites of sites, and so on, the last kind is like that. Here every stage
can be entered further, and the return from there restores it exactly.

One can also picture the structure as the base stage of an action model. A return is an arrow to
a stage of the same kind. An entrance is given by a free ultrafilter on the indices and leads to
the ultrapower by it, sending $x$ to the class of $n\mapsto h_nx$; iterating gives ultrapowers
along sequences of ultrafilters, and along well-founded trees of them as in
[[iterated-ultrafilter-fronts]]. "For almost all sequences" is what all of these have in common.
This picture is not used below, and the action model is not written out: necessity is computed
in the structure itself, by the lemma on necessity.

## Why this is a model of C

The structure interprets the language directly. An assignment $g$ gives each variable a value in
the domain of its type; $jg$ and $h_sg$ are taken place by place. Every term $M$ of type $\tau$
gets a denotation $[\![M]\!]^g\in K_\tau$, by recursion on $M$ for all assignments at once:

- $[\![x]\!]^g:=g(x)$, and $[\![MN]\!]^g:=[\![M]\!]^g\cdot[\![N]\!]^g$.
- $[\![\lambda x^\sigma\, .\,M]\!]^g$, for $M$ of type $\rho=\bar\rho t$, has the layers

  $$
  E_m:=\{(a,\bar y):\bar y\in E_0\bigl([\![M]\!]^{(j^mg)[x:=a]}\bigr)\},\qquad
  G_m(s):=\{(a,\bar y):\bar y\in E_0\bigl([\![M]\!]^{(h_sj^mg)[x:=a]}\bigr)\},
  $$

  where $E_0(z)$ is the extension of layer 0 of $z$. (For a formula $M$, $E_0$ is its truth value.)
- The logical constants denote uniform entities: negation $u(\{p:p\text{ not true}\})$, conjunction
  $u(\{(p,q):p,q\text{ true}\})$, the universal quantifier at $\sigma$
  $u(\{F\in K_{\sigma t}:E^F_0=K_\sigma\})$, and identity at $\sigma$ $u(\{(a,a):a\in K_\sigma\})$.
- A constant of the signature denotes a uniform entity: an individual name the individual, a
  relational name $\top_\tau$.

A formula is *true under $g$* when its denotation is a true proposition.

**Transport.** For every term $M$ and assignment $g$,

$$
[\![M]\!]^{jg}=j[\![M]\!]^g,\qquad[\![M]\!]^{h_sg}=h_s[\![M]\!]^g\ \text{ for almost all }s. \tag{2}
$$

By induction on $M$. For a variable there is nothing to prove; for a constant the entity is
uniform; for an application use (1). For an abstract no induction hypothesis is needed. Layer $m$
of $[\![\lambda x\, .\,M]\!]^{jg}$ is defined from the assignments $j^{m+1}g$ and $h_sj^{m+1}g$, as
is layer $m+1$ of $[\![\lambda x\, .\,M]\!]^g$. And $[\![\lambda x\, .\,M]\!]^{h_ng}$ has in layer 0
the extension defined from $h_ng$, which is $G_0(n)$, and the forecast defined from $h_sh_ng$,
which is $G_0{\restriction}n$; its layer $m\ge1$ is defined from $j^mh_ng=j^{m-1}g$.

**Truth conditions.** By the choice of the uniform entities and the definition of application:
$\neg\varphi$ is true under $g$ iff $\varphi$ is not; $\varphi\land\psi$ iff both are;
$\forall x^\sigma\, .\,\varphi$ iff $\varphi$ is true under $g[x:=a]$ for every $a\in K_\sigma$;
and $M=N$ iff $[\![M]\!]^g$ and $[\![N]\!]^g$ are the same entity. If identity is instead defined
by indiscernibility, $\forall X^{\sigma t}\, .\,Xa\to Xb$, it comes to the same, since every
subset of $K_\sigma$ is the layer-0 extension of some entity.

**Substitution, β and η.** $[\![M[N/x]]\!]^g=[\![M]\!]^{g[x:=[\![N]\!]^g]}$, by induction on $M$;
the case of an abstract uses (2) for $N$. Then

$$
[\![\lambda x\, .\,M]\!]^g\cdot b=[\![M]\!]^{g[x:=b]}:
$$

layer $m$ of the left side has extension
$\{\bar y:\bar y\in E_0([\![M]\!]^{(j^mg)[x:=j^mb]})\}$, which by (2) is the extension of layer $m$
of the right side, and likewise for the forecasts, at almost all $s$. And
$[\![\lambda x\, .\,Mx]\!]^g=[\![M]\!]^g$ when $x$ is not free in $M$, again by (2).

**C holds.** By the truth conditions the formulas true under every assignment contain the
theorems of H: the propositional and quantifier axioms and rules are those of a structure with
classical truth conditions in which every term denotes, identity is identity, and β- and
η-equivalent terms have the same denotation. They contain every instance of Logical
Equivalence: if $\varphi\leftrightarrow\psi$ is a theorem of H, then $\varphi$ and $\psi$ have
the same truth value under every assignment, so the two abstracts
$\lambda\bar x\, .\,\varphi$ and $\lambda\bar x\, .\,\psi$ have the same layers under every
assignment, their layers being defined from those truth values. C is the smallest H-theory
containing Logical Equivalence, so every theorem of C is true in the structure. A principle
*holds* in the model when it is true in it.

## Necessity

**Lemma (necessity).** For a formula $\varphi$ and an assignment $g$: $\Box\varphi$ is true under
$g$ iff, for every $m$, $\varphi$ is true under $j^mg$ and, for almost all $s$, true under
$h_sj^mg$.

*Proof.* $\Box\varphi$ is $\varphi=\top$, so it is true iff $[\![\varphi]\!]^g=\top_t$, that is,
iff every layer of $[\![\varphi]\!]^g$ is full. By (2), layer $m$ of $[\![\varphi]\!]^g$ has as
extension the truth value of $\varphi$ under $j^mg$, and as forecast, at almost all $s$, the truth
value of $\varphi$ under $h_sj^mg$. $\square$

So necessity is truth after any number of returns followed by almost any sequence of entrances.
"Almost all" depends on $m$, and it is not closed under negation: a condition that fails at
infinitely many indices $n$ does not hold for almost all sequences, though its negation need not
either.

**Corollary (closed sentences).** A closed sentence has no parameters, and the constants denote
uniform entities, which $j$ and $h_s$ fix. So every layer of its denotation records its truth
value: it denotes $\top_t$ or $\bot_t$, and if true it is necessary.

**Corollary (order on propositions).** $p\le q$ iff, for every $m$, the truth value in layer $m$
of $p$ is at most that of $q$, and the same for the forecasts at almost all $s$. So the
propositions form the Boolean algebra $\prod_m(2\times\mathbb T)$, where $\mathbb T$ is the algebra
of forecasts of truth values. $\mathbb T$ has no atoms. Let $g\not\equiv0$. If $g(n)=1$ for
infinitely many indices $n$, put $g$ to $0$ at every second one of them. Otherwise
$g{\restriction}n\not\equiv0$ for infinitely many $n$, since otherwise $g$ would vanish on a broad
tree; put $g$ to $0$ beyond every second one of those. Either way the result is below $g$,
differs from it and is not $0$. Hence the atoms of the propositions are the propositions with a
single truth value $1$, in one layer, and everything else $0$.

**Lemma (finiteness).** A relation $X$ is [[finite-relations|finite]] in the model iff the
extension of its layer 0 is a finite set.

*Proof.* By induction on $k$, the numeral $\operatorname{Suc}^k\mathbf 0$ is true of $X$ iff
$E^X_0$ has exactly $k$ members: $\mathbf 0$ is true of the relations with empty $E_0$, and
$E_0(X-\bar y)=E^X_0\setminus\{\bar y\}$. The numerals are finite cardinalities, in C. Conversely
let $W$ be an entity whose layer 0 has as extension the set of denotations of the numerals. Then
$W\mathbf 0$ and $\forall Y\, .\,WY\to W(\operatorname{Suc}Y)$ are true, so a finite cardinality
is the denotation of a numeral. $\square$

## Every inextensible relation is finite

Let $F$ be a relation with $E:=E^F_0$ infinite; write $A$ for its set of argument tuples and fix
a function $G$ representing the forecast of its layer 0. We show that $F$ is not inextensible. By
the lemma on necessity, $\operatorname{Inextensible}(F)$, which is
$\Box\operatorname{WeaklyInextensible}(F)$, requires that $F$ is weakly inextensible and that
$h_nF$ is weakly inextensible for all but finitely many $n$.

*Case 1: $E\not\subseteq j[G(n)]$ for infinitely many $n$.* For such an $n$ take
$\bar a\in E\setminus j[G(n)]$, and let $T$ have the layers

$$
T_0:=\text{full},\qquad T_1:=(A\setminus\{\bar a\},[s\mapsto A]),\qquad T_m:=\text{full}\ (m\ge2).
$$

The instances of $h_nF$ are the members of $G(n)$. For such a $\bar y$, $T\cdot\bar y=\top$: the
only layer of $T$ that is not full is layer 1, which asks whether $j\bar y\ne\bar a$, and
$\bar a\notin j[G(n)]$. So every instance of $h_nF$ necessarily satisfies $T$. But
$h_nF\le T$ fails, by the lemma on necessity with one return: $jh_nF=F$ holds of $\bar a$, and
$jT$, whose layer 0 is $T_1$, does not. So $h_nF$ is not weakly inextensible, for infinitely many
$n$.

*Case 2: $E\subseteq j[G(n)]$ for all $n$ outside a finite set $Z$.* Choose distinct
$\bar x_n\in E$ for $n\notin Z$, and $\bar b_n\in G(n)$ with $j\bar b_n=\bar x_n$. Let $X$ have
layer 0 $(A,[H])$ with

$$
H(s):=\{\bar y:j^{|s|-1}\bar y\ne\bar b_{s_1}\}\quad(s_1\notin Z),\qquad H(s):=A\quad(s_1\in Z),
$$

where $s_1$ is the first term of $s$, and every other layer full. Let $\bar e\in E$. Then $X\cdot\bar e=\top$: its layer 0 has the
forecast $s\mapsto[\,j^{|s|-1}h_s\bar e\ne\bar b_{s_1}]=[\,h_{s_1}\bar e\ne\bar b_{s_1}]$, and
$h_n\bar e=\bar b_n$ implies $\bar e=jh_n\bar e=\bar x_n$, which holds for at most one $n$; leaving
that index and $Z$ out gives a broad tree. So every instance of $F$ necessarily satisfies $X$.
But $F\le X$ fails: for every $n\notin Z$, $h_nF$ holds of $\bar b_n$ and $h_nX$, whose layer 0
has extension $H(n)$, does not. So $F$ is not weakly inextensible.

In both cases $F$ is not inextensible. So an inextensible relation has a finite extension, and is
finite by the lemma on finiteness. This is Finite Inextensibility; it is a closed sentence, so it
is necessary.

In particular the numbers at type $t$ are not rigid: their extension is the set of denotations of
the numerals, which is infinite because there are infinitely many propositions. Since
$I^*_t$ is true and closed, hence necessary, Arithmetic Necessitism fails at $t$.

## Every weakly rigid relation is finite

Let $F$ be weakly persistent with $E$ infinite, and take distinct
$\bar e_1,\bar e_2,\ldots\in E$. By weak persistence $F\cdot\bar e_k=\top$, so
$h_n\bar e_k\in G(n)$ for all $n$ from some $N_k$ on. Let $k(n)$ be the largest $k\le n$ with
$N_1,\ldots,N_k\le n$, for $n\ge N_1$. It is nondecreasing and unbounded, so takes each value
finitely often. Put $\bar b_n:=h_n\bar e_{k(n)}\in G(n)$ and define $X$ from the $\bar b_n$ as in
case 2. For $\bar e\in E$, $h_n\bar e=\bar b_n$ implies $\bar e=\bar e_{k(n)}$, since $h_n$ is
injective, and that holds for finitely many $n$. So every instance of $F$ necessarily satisfies
$X$, while $F\le X$ fails as before. So $F$ is not weakly inextensible: a weakly rigid relation
has a finite extension. This is Finite Weak Rigidity.

## Propositions: atoms, actuality, completeness

Let $\alpha$ be the proposition with truth value $1$ in layer 0 and everything else $0$. It is
true, and it is an atom. Each of its images $j^m\alpha$ and $h_sj^m\alpha$ is $\bot$ or again a
proposition with a single $1$: $j^m\alpha=\bot$ for $m\ge1$, and $h_s\alpha$ has its $1$ in layer
$|s|$. An atom or $\bot$ entails every proposition or its negation, so by the lemma on necessity
$\Box\forall q\, .\,\alpha\le q\lor\alpha\le\neg q$. That is Strong Actuality. It is not Vanishing
Actuality: after an entrance $\alpha$ is false, and a return makes it true again.

Atomicity fails at $t$. The proposition whose only nonzero entry is the forecast of layer 0,
constantly $1$, is not $\bot$, and no atom is below it.

Countable Boolean Completeness fails at $t$. Split the positive integers into infinitely many
infinite sets $B_0,B_1,\ldots$, and let $q_k$ be the proposition whose only nonzero entries are
the values $1$ of the layer-0 forecast at the sequences $(n)$ with $n\in B_k$. A proposition $z$
is an upper bound of the $q_k$ iff, for each $k$, its layer-0 forecast is $1$ at $(n)$ for all but
finitely many $n\in B_k$. Given an upper bound, put its layer-0 forecast to $0$ at one such $(n)$
for each $k$: the result is an upper bound, and the first does not entail it, since they differ
at infinitely many indices. So there is no least upper bound. The property with extension
$\{q_k:k\in\mathbb N\}$ is countable relative to $t$, by the relation with extension the pairs of
$q_k$ and the $k$th numeral, the numerals being pairwise distinct.

## .2 holds and McKinsey fails

Suppose $\Diamond\Box p$. By the lemma on necessity applied to $\Box\neg\Box p$, either
$j^mp=\top$ for some $m$, or $h_sj^mp=\top$ for some $m$ and $s$. In both cases the layers of $p$
from $m$ on are full. Then every image $j^{m'}p$ and $h_sj^{m'}p$ contains full layers, so none is
$\bot$, and $\Box\Diamond p$. So .2 holds.

Let $p$ have every layer equal to $(0,[g])$, where $g$ is $1$ at the sequences of length one and
$0$ elsewhere. Every image of $p$ contains layers of $p$, so it is neither $\top$ nor $\bot$.
Hence $\Box\Diamond p$ and $\neg\Diamond\Box p$: McKinsey fails.

## Choice

Transversal Choice is a statement about layer-0 extensions, which are arbitrary: a transversal of
the equivalence relation that is the layer-0 extension of $R$ is the layer-0 extension of some
entity.

For Intensional Choice let $\Box\exists x\, .\,Fx$. By the lemma on necessity every layer of $F$
has a nonempty extension and a forecast with nonempty values on a broad tree. Choose one member
of each of these sets, and let $G$ have the singletons of the chosen members as its extensions
and forecast values. Then $G\le F$ and $\Box\exists!x\, .\,Gx$.

## Other facts

There is one individual, so the Infinity Schema fails at $e$; and since "two individuals" is a
closed sentence, it is impossible, so Potential Infinity fails at $e$. The Axiom of Infinity at
$t$ is true by the lemma on finiteness, and closed, so necessary.

The Barcan formula fails at $t$: case 2 applied to the universal property of propositions gives a
property that necessarily holds of every proposition and does not necessarily hold of all
propositions. Distinctness is not necessary: $\alpha\ne\bot$, and $j\alpha=j\bot$. The map derives
both from the verdicts above.

Weak inextensibility alone does not give finiteness: for any $X$,
$\lambda\bar z\, .\,\alpha\land X\bar z$ is weakly inextensible, as under Actuality in general, so
Finite Weak Inextensibility fails. Whether Finite Weak Inextensibility implies Actuality remains
open ([[finite-weak-inextensibility-without-finitude]]).

Not settled here: the Analytic Necessitism principles, Mathematical Possibilism, Irrecoverability,
the principles comparing atoms, self-atoms and strong atoms, whether truths are 5-necessary or
two-hat necessary, and the signature principles other than No Contingency.

## Irrecoverability, strong atoms and two-hat necessity

Added by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026. These settle three
of the questions listed just above as not settled.

By the lemma on necessity, $\Diamond\varphi$ is true under $g$ iff for some $m$ either $\varphi$ is
true under $j^mg$, or the set of $s$ for which $\varphi$ is true under $h_sj^mg$ meets every broad
tree.

**Irrecoverability fails.** Let $p$ have truth value $1$ in its even layers, $0$ in its odd
layers, and every forecast $0$. Under $h_sj^mg$ with $s$ nonempty, the layer-0 extension of the
image of $p$ is $G^p_m(s)=0$; so the worlds the base sees where $p$ is true are those given by
$j^m$ with $m$ even. Fix such an $m$ and let $q$ be the atom $a$ whose only $1$ is the truth value
of layer 0. Under $j^mg$, $q$ is true. One further return makes $p$ false (layer $m+1$), a second
makes it true again (layer $m+2$), and there the image of $q$ is $j^2a=\bot$, so $\Diamond q$ is
false. Hence $\forall q\, .\,q\to\Box(\neg p\to\Box(p\to\Diamond q))$ fails at every world where
$p$ is true that the base sees, and Irrecoverability fails for $p$. The worlds $j^m$ form an
ascending chain of clusters, each $j^m$ seeing all the $h_sj^m$ and these seeing $j^m$ back, and
$p$ alternates along the chain; this is the chain of [[full-omega-chain-new-individuals]] in the
form the stack allows. Since No Pure Contingency holds, □Irrecoverability would follow from
Irrecoverability, and it fails too.

**Every atom is strong, necessarily.** At a relational type, by the lemma on necessity,
$X\le Y$ iff for every $m$ the layer-$m$ extension of $X$ is included in that of $Y$ and so are
the layer-$m$ forecasts at almost all sequences. The forecasts of sets have no atoms, by the
splitting argument for $\mathbb T$ above, so the atoms are the entities with a single
singleton extension in one layer and everything else empty. The return sends such an atom to an
atom one layer up, or to $\bot$ when its singleton is in layer $0$; an entrance pushes it one
layer down, with empty layers on top. An atom decides every entity of its type. So every image of
an atom decides every entity, and every atom is a strong atom. The sentence saying so is closed,
so it is necessary.

**Truths are two-hat necessary, necessarily.** Let $a$ be as above and let $p$ be true. Write
$\hat\Diamond x:=\forall v\, .\,v\to\Diamond(x\land\Diamond v)$, the dual of ND-necessity. We show
$\Box(\hat\Diamond a\to p)$, so that $a$ witnesses $\hat{\hat\Box}p$. Under $g$ itself $p$ is true.
Under $j^mg$ with $m\ge1$, and under $h_sj^mg$ with $m\ge1$, the image of $a$ is $\bot$, so
$\hat\Diamond a$ is false. Under $h_sg$ with $s$ nonempty the image of $a$ is the atom whose $1$ is
in layer $|s|$; it is true only after exactly $|s|$ returns, and there the image of the true atom
$v:=a$, taken as a value under $h_sg$, is $j^{|s|}a=\bot$. So $\hat\Diamond a$ is false
there as well. The sentence "every truth is two-hat necessary" is closed, so it is necessary, and
by the chain $\hat{\hat\Box}\le\Box_5$ truths are also 5-necessary.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C; §§3.4–3.5, pp. 55–61, action models
