# Analytic Necessitism, instance by instance

Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 12 December 2026. The plan
(constant intensions at every relational type, transports $h\cdot d$ in place of
fixed entities at type $t$, vacuity at type $e$ where no world has a continuum of
individuals, failure where arrows collapse) was suggested by Cian Dorr.

Analytic Necessitism and its second-order form are schemas: one sentence for each
type $\sigma$ (and, for the second-order form, each $n\ge1$),

$$
\Diamond\exists\mathfrak R\,.\,\operatorname{Real}_\sigma(\mathfrak R)\;\to\;
\exists\mathfrak R\,\mathcal P_1\cdots\mathcal P_n\,.\,\operatorname{RigidStr}(\mathfrak R)\land
\Box\operatorname{Real}_\sigma(\mathfrak R)\land\textstyle\bigwedge_{k\le n}\operatorname{RepPower}_k(\mathcal P_k,\mathfrak R).
$$

A model satisfies the principle only if it satisfies every instance. This note says
what an instance requires of an action model, gives the constructions that settle
all instances at once in several families of models, and gives a failure criterion.
It replaces eight arguments that built a rigid structure at a single type.

Throughout, $W_0$ is the evaluation object, an *arrow* is an arrow out of $W_0$
unless another source is named, $h\cdot x$ is the transport of $x$ along $h$, and
an entity of relational type is given by its extensions at the arrows out of its
object ([[tagged-tuples]]). $\mathcal P(\omega)$ is the set of sets of natural
numbers. No choice is used anywhere in this note, except where a model's own
description uses it.

## 1. Carried structures

Fix a type $\sigma$. A *separated continuum* at $\sigma$ is a family
$(d_A)_{A\subseteq\omega}$ of entities of type $\sigma$ at $W_0$ such that
$h\cdot d_A\ne h\cdot d_B$ for every arrow $h$ and all $A\ne B$. For a set $T$ of
$k$-tuples of sets of natural numbers, the relation *carried* by $T$ is the
intension $\hat T$ of type $\sigma^kt$ at $W_0$ whose extension at an arrow $h$ is

$$\hat T_h:=\{(h\cdot d_{A_1},\dots,h\cdot d_{A_k}):(A_1,\dots,A_k)\in T\},$$

and the *carried power* of arity $k$ is the intension $\mathcal P_k$ of type
$(\sigma^kt)t$ whose extension at $h$ is $\{h\cdot\hat T:T\subseteq\mathcal P(\omega)^k\}$.
(The extension of $h\cdot\hat T$ at an arrow $i$ out of the target of $h$ is
$\hat T_{i\circ h}$, the same formula one object on.) A separated continuum is
*carried* when every $\hat T$ and every $\mathcal P_k$ is in the domain at $W_0$.
The domains being closed under transport, their transports are then in the domains
of the targets.

**Lemma 1 (carried structures).** If $(d_A)$ is a carried separated continuum at
$\sigma$, then the consequent of every instance of Second-Order Analytic
Necessitism at $\sigma$ holds at $W_0$, hence that of Analytic Necessitism too:
with

$$N:=\widehat{\{\{n\}:n\in\omega\}},\quad 0:=d_{\{0\}},\quad
S:=\widehat{\{(\{n\},\{n+1\})\}},\quad X:=\widehat{\mathcal P(\omega)},\quad
E:=\widehat{\{(\{n\},A):n\in A\}},$$

$\mathfrak R:=(N,0,S,X,E)$ is rigid and necessarily a real number structure, and
$\mathcal P_k$ is a represented power of arity $k$ for it.

*Proof.* Identity among the carried entities is literal: the relation carried by
$\{A\}$ has $\{h\cdot d_A\}$ as its extension at each $h$, so at every arrow it
holds of $h\cdot d_A$ alone, and an entity identical to $h\cdot d_A$ in the model's
sense has that property and so is $h\cdot d_A$. Fix an arrow $h$ with target $V$.
Since $A\mapsto h\cdot d_A$ is injective, the extensions of $N,S,X,E$ at $h$ are an
isomorphic copy of $\omega$ with its successor, $\mathcal P(\omega)$ and
membership (a set $\{n\}$ standing for the number $n$). So the clauses on zero and
successor, on membership and extensionality hold at $h$. Leastness: a property at
$V$ whose extension at $1_V$ contains $h\cdot d_{\{0\}}$ and is closed under the
successor contains every $h\cdot d_{\{n\}}$, by induction in the metatheory.
Fullness: given a property $Y$ at $V$, let $A$ be the set of $n$ with
$h\cdot d_{\{n\}}$ in the extension of $Y$ at $1_V$; the real $h\cdot d_A$ has just
those members. So $\operatorname{Real}_\sigma(\mathfrak R)$ holds at every arrow.

Rigidity. Let $Q$ be $\hat T$ or $\mathcal P_k$. By construction its extension at
$i\circ h$ is the set of transports along $i$ of the members of its extension at
$h$. Persistence at $h$ is the inclusion $\supseteq$. Inextensibility at $h$: if
$Y$ at $V$ is such that every member $x$ of $Q_h$ has $i\cdot x$ in the extension
of $Y$ at $i$ for every $i$ out of $V$, then $Q_{i\circ h}$, consisting of such
$i\cdot x$, is included in the extension of $Y$ at $i$. Numbers and reals are
necessarily distinct because the family is separated. So $\operatorname{RigidStr}(\mathfrak R)$.

Powers. $\mathcal P_k$ is rigid, as just shown. Its instances at $W_0$ are the
$\hat T$, which are rigid and hold only of numbers and reals. At an arrow $h$ into
$V$ and for a $k$-ary relation $R$ at $V$, let $T$ be the set of tuples $\bar A$
with $(h\cdot d_{A_1},\dots,h\cdot d_{A_k})$ in the extension of $R$ at $1_V$; then
$h\cdot\hat T$ is an instance of $\mathcal P_k$ at $h$ that agrees with $R$ on the
numbers and reals. $\square$

**Lemma 2 (lifting).** If there is a carried separated continuum at $t$, there is
one at every relational type. More generally a carried separated continuum at
$\tau$ gives one at every relational type that has $\tau$ among its argument
types, and one at $\bar\rho\bar\pi t$ when $\tau=\bar\pi t$.

*Proof.* For $\sigma=\bar\rho t$ put $d'_A:=\lambda\bar x\,.\,d_A$. Transport
commutes with $\lambda$, the domains are nonempty, so $h\cdot d'_A=\lambda\bar x\,.\,h\cdot d_A$
and the family is separated. Its carried relations and powers are definable from
those of $(d_A)$, for instance
$\hat T'=\lambda\bar Y\,.\,\exists\bar p\,(\hat T\bar p\land\bigwedge_iY_i=\lambda\bar x\,.\,p_i)$,
and a model's domains are closed under definability. The other cases use
$\lambda\bar x\,.\,x_i=d_A$ and $\lambda\bar y\,.\,d_A$ in the same way. $\square$

**Lemma 3 (what an instance needs).** Call the model *extensionally full* at an
object $V$ when every set of tuples of entities at $V$ is the extension at $1_V$ of
a relation in the domain.

1. If the model is extensionally full at $V$, there is a real number structure at
   $\sigma$ at $V$ iff $\mathcal P(\omega)$ injects into the entities of type
   $\sigma$ at $V$.
2. In any action model, if $\operatorname{RigidStr}(\mathfrak R)\land\operatorname{Real}_\sigma(\mathfrak R)$
   holds at $W_0$, then the numbers of $\mathfrak R$ include infinitely many
   entities that every arrow sends to pairwise distinct entities; if the model is
   extensionally full at $W_0$, its reals are a separated continuum.

*Proof.* (1) Given an injection $f$, the sets of tuples that copy $\omega$ and
$\mathcal P(\omega)$ onto the $f(\{n\})$ and the $f(A)$ are extensions of relations
in the domain; leastness and fullness hold as in Lemma 1. Conversely, in a real
number structure the entities $n_0:=0$, $n_{k+1}:=$ the successor of $n_k$ are
pairwise distinct, and for each $A$ extensional fullness gives a property true of
just the $n_k$ with $k\in A$, hence, by fullness and extensionality of the
structure, a unique real with just those among the $n_k$ as members; $A\mapsto$
that real is injective. (2) The $n_k$ are pairwise distinct numbers, and
$\operatorname{RigidStr}$ makes distinct numbers and reals necessarily distinct,
which in an action model says that every transport keeps them distinct. $\square$

So in a *full* action model the instance at $\sigma$ holds exactly when either no
object reachable from $W_0$ has $\mathcal P(\omega)$ injecting into its entities of
type $\sigma$, or there is a separated continuum at $\sigma$ at $W_0$ (which is
then carried, every intension being in the domain).

## 2. Type $t$: coloured arrows

A proposition at $W_0$ is a set of arrows, and $h\cdot p=\{i:i\circ h\in p\}$
depends only on which arrows $i\circ h$ *after* $h$ are in $p$. In a one-object
model the only propositions fixed by every arrow are $\bot$ and $\top$, so fixed
(constant) entities cannot serve at type $t$. What is needed is a continuum of
propositions that differ after every arrow.

A *recurrent colouring* is a function $c$ from the arrows out of $W_0$ to the
natural numbers such that every arrow is followed by arrows of every colour: for
every arrow $h$ and every $n$ there is an arrow $i$ out of the target of $h$ with
$c(i\circ h)=n$. Put $d_A:=\{k:c(k)\in A\}$.

**Lemma 4.** The $d_A$ of a recurrent colouring are a separated continuum at $t$.

*Proof.* For $A\ne B$ and an arrow $h$ take $n$ in one of $A,B$ and not the other
and $i$ with $c(i\circ h)=n$; then $i$ is in exactly one of $h\cdot d_A$,
$h\cdot d_B$. $\square$

So in a model with a recurrent colouring whose carried relations and powers are in
the domain, every instance at $t$ and at every relational type holds (Lemmas 1,
2, 4). In a full model the carried entities are in the domain. In an ideally full
model with finite pins ([[pinning]]) they are whenever $c(k)$ depends only on the
values of $k$ on a fixed finite set $N_0$ of points: then $h\cdot d_A$ depends only
on the values of $h$ on $N_0$, so every $\hat T$ and $\mathcal P_k$ is pinned down
by $N_0$.

Examples. A point $x_0$ and a labelling $\pi$ of the points by numbers such that
after every arrow $h$ the later arrows send $h(x_0)$ to points of every label:
$c(k):=\pi(k(x_0))$, pinned down by $\{x_0\}$. In a free monoid, or a free product
with a free factor on generators $f_1,f_2,\dots$: $c(w):=n$ when the last-applied
letter of $w$ is $f_{n+1}$, and $0$ otherwise. On the chain $\omega$:
$c(f_{0k}):=$ the exponent of $2$ in $k+1$.

In a full model the criterion at $t$ is exact (Lemma 3): the instance at $t$ fails
just when some reachable object has $\mathcal P(\omega)$ injecting into its
propositions and no continuum of propositions at $W_0$ differs after every arrow.
An arrow with no retraction is no obstacle (the monoid of surjections of an
infinite set, the chain $\omega$ and the free monoids all have recurrent
colourings). What is an obstacle is an arrow $h$ whose transport takes only
finitely many values on the propositions of $W_0$: one followed by only finitely
many arrows $i\circ h$, a dead end for instance, or one into an object with
finitely many propositions.

**Lemma 5 (failure at $t$).** In any action model, if some arrow $h$ out of $W_0$
sends the propositions at $W_0$ to only finitely many propositions, and a real
number structure at type $t$ exists at some object reachable from $W_0$, then the
instance of Analytic Necessitism at $t$ fails.

*Proof.* The antecedent holds. If $\operatorname{RigidStr}(\mathfrak R)\land
\operatorname{Real}_t(\mathfrak R)$ held at $W_0$, Lemma 3(2) would give infinitely
many propositions with pairwise distinct transports along $h$. $\square$

The same argument at type $e$: if every infinite set of individuals at $W_0$
contains two that some arrow out of $W_0$ identifies, while a real number
structure of individuals is possible, the instance at $e$ fails. This is the
general condition behind the failure in the graded-maps models, where a constant
map identifies any two individuals.

## 3. Type $e$

The instance at $e$ holds in each of these cases.

- No reachable object has a real number structure of individuals. This is so when
  every reachable object has finitely many individuals (a real number structure
  has infinitely many numbers), and when the model is extensionally full at every
  reachable object and at none does $\mathcal P(\omega)$ inject into the
  individuals (Lemma 3(1)); in particular when the individuals are countable. In
  an extensionally full model a countable infinity of individuals does *not* make
  the antecedent true.
- There is a carried separated continuum of individuals. This is so when the
  individuals are the same set $D$ at every reachable object, every arrow acts on
  them as the identity, $\mathcal P(\omega)$ injects into $D$ by $A\mapsto a_A$,
  and the domains hold the relations with the same extension at every arrow: the
  carried relations of $(a_A)$ are such relations.

With fixed individuals $D$ in a model that has codomain intensions the instance
therefore holds whatever $D$ is: if $\mathcal P(\omega)$ injects into $D$ the
second case applies, and if not, the first, such a model being extensionally full.

## 4. Relational types by codomain-only intensions

Let $\sigma=\bar\sigma t$ with $\bar\sigma$ nonempty, in a model whose domains
hold every intension whose value at an arrow depends only on the arrow's codomain
(so that it is extensionally full at every reachable object). Suppose that for
each reachable object $U$ a map $f_U$ of the $\bar\sigma$-tuples at $U$ onto the
natural numbers is given. (A sequence of pairwise distinct entities at $U$ of one
of the argument types gives one: send a tuple to $n$ when its entry there is the
$n$th term, and to $0$ otherwise.) Let $d_A$ be the intension whose extension at an arrow into
$U$ is $f_U^{-1}[A]$. Its transport along an arrow into $U'$ is the like intension
at $U'$, whose extension at $1_{U'}$ is $f_{U'}^{-1}[A]$; so the family is
separated, and its carried relations and powers depend only on the codomain. By
Lemma 1 the instances at $\sigma$ hold. With one object the $d_A$ are constant
intensions fixed by every arrow, the construction of the withdrawn arguments, here
at every relational type whose argument tuples are infinite.

**Countably many propositions.** Suppose the model has codomain intensions and
that at every reachable object the propositions are countably infinite, an
enumeration being given for each object. Then:

- the instance at $t$ is vacuous (Lemma 3(1), by Cantor's theorem);
- every relational type has, at every reachable object, the sequence
  $\lambda\bar x\,.\,p_n$ of pairwise distinct entities, $p_n$ the enumerated
  propositions, so every type $\bar\sigma t$ with an argument type other than $e$
  is settled by the construction above;
- if the individuals at every reachable object are countably infinite and
  enumerated, the instance at $e$ is vacuous and the types $e^kt$ are settled by
  the construction above;
- if there is one individual $a$ at every object, the instance at $e$ is vacuous,
  and so is the instance at $e^kt$: $Y\mapsto Y(a,\dots,a)$ is an injection of the
  entities of type $e^kt$ at an object into its propositions, since two such
  entities differ at some tagged tuple $\langle(a,\dots,a),k\rangle$ and then $k$
  is in one of the two propositions and not the other.

So Analytic Necessitism and its second-order form hold in such models. In an
ideally full one-object model on $\mathbb N$ with finite pins the propositions are
countable just when every point has a finite orbit: a proposition is a set of
restrictions of arrows to some finite set of points, and these are finitely many
for each finite set when orbits are finite, while a point with an infinite orbit
gives a continuum of propositions $\{k:k(x)\in A\}$.

## 5. Full models with finitely many arrows and fixed individuals

Let the model be full, with finitely many arrows out of every reachable object
(hence finitely many reachable objects), the individuals the same set $D$ at every
object and fixed by every arrow. Every instance holds. Type $e$ is §3. Let
$\sigma=\bar\sigma t$ ($\bar\sigma$ possibly empty), and write $T_U$ for the set of
tagged tuples at $U$, the disjoint union over the arrows $k$ out of $U$ of the
sets of $\bar\sigma$-tuples at the target of $k$; the entities of type $\sigma$ at
$U$ are the subsets of $T_U$.

*Uniformity.* For every type $\tau$, whether the entities of type $\tau$ at $U$
are finitely many does not depend on the reachable object $U$; and for relational
$\tau$ they map onto $\omega$ iff they are infinite. Induction on $\tau$: for $e$
the set is $D$. For $\tau=\bar\tau t$ the entities are the subsets of a set $T$,
finitely many iff $T$ is finite, and mapping onto $\omega$ iff $T$ is infinite
(send a finite subset to its size). And $T$ is infinite iff some argument type has
infinitely many entities at the target of some arrow out of $U$, which by the
induction hypothesis does not depend on $U$. It follows that whether the
$\bar\sigma$-tuples at $U$ map onto $\omega$ does not depend on $U$: if some
relational argument type is infinite they do, by projection; otherwise the tuples
are $D^m\times F_U$ with $F_U$ finite and nonempty, which maps onto $\omega$ iff
$D^m$ does (a map of a finite union onto $\omega$ maps one of the pieces onto an
infinite subset of $\omega$).

*The instance.* If no reachable object has a real number structure at $\sigma$,
the instance is vacuous. Otherwise $\mathcal P(\omega)$ injects into the subsets
of some $T_V$ (Lemma 3(1)), so $T_V$ maps onto $\omega$ (Kuratowski: a set whose
power set is Dedekind-infinite maps onto $\omega$), so the $\bar\sigma$-tuples at
the target of one of the finitely many arrows out of $V$ do, and hence those at
every reachable object do. Choose such maps $f_U$ for the finitely many reachable
objects and apply §4; the model is full, so the carried entities are in the
domain.

With one individual every type is finite at every object and all instances are
vacuous.

## 6. Symmetric one-object models

Let the model have one object with a symmetry group $G$ ([[symmetry-constraint]]),
every entity being symmetric and finitely supported: each entity is fixed by
transport along every symmetry that fixes some finite set of points pointwise, and
a relation pinned down by a finite set $F$ has the same extension at such a
symmetry as at the identity. Write $G_F$ for the symmetries fixing $F$ pointwise.

**Lemma 6 (no successor among few fixed entities).** Suppose that there is a
finite set $F_0$ of points such that for every finite $F\supseteq F_0$ only finitely many
entities of type $\sigma$ are fixed by every member of $G_F$, and that identity at
$\sigma$ is literal. Then there is no real number structure at $\sigma$.

*Proof.* Let $(N,0,S,X,E)$ be one and let $F\supseteq F_0$ be finite, with $0$
fixed by $G_F$ and $S$ pinned down by a subset of $F$. For $g\in G_F$ the
extension of $S$ at the identity is closed under transport by $g$: if $(a,b)$ is
in it, symmetry puts $(g\cdot a,g\cdot b)$ in the extension at $g$, which is the
extension at the identity. So if a number $a$ is fixed by $G_F$, so is its
successor $b$: $(a,g\cdot b)$ is in the extension, and a number has one successor.
By induction $0$ and its iterated successors, infinitely many entities, are all
fixed by $G_F$. $\square$

In the symmetric ideally-full models with finite pins whose arrows are all the
surjections of $\mathbb N$, or enough of them, the hypothesis holds at $e$, $t$
and $e^mt$. The pattern of proof, for a proposition $p$ fixed by $G_F$ and pinned
down by a finite set $N$: $p$ is then pinned down by $g(N)$ for every $g\in G_F$
(since $i\in p$ iff $i\circ g^{-1}\in p$, which depends on the values of $i$ on
$g(N)$). Take $g$ moving $N\setminus F$ off $N$. Given arrows $k,k'$ that agree on
$F$, an arrow $k''$ agreeing with $k$ on $N$ and with $k'$ on $g(N)$ (*amalgamation*)
gives $k\in p$ iff $k''\in p$ iff $k'\in p$. So $p$ is pinned down by $F$; being
symmetric, it is a union of classes of restrictions $k|_F$ under composition with
symmetries, of which there are finitely many. The same argument shows an entity
$Y$ of type $e^mt$ fixed by $G_F$ to be pinned down by $F$, and symmetry makes its
extension at $k$ invariant under $G_{k(F)}$, which has finitely many orbits on
$m$-tuples; so there are finitely many such $Y$. The individuals fixed by $G_F$
are those of $F$ and finitely many distinguished ones. The conditions recorded on
the models say how amalgamation goes in each.

At the remaining types $\bar\sigma t$, those with an argument type other than $e$,
constant intensions work as in §4, with values invariant under $G$: given a
sequence of propositions $p_1,p_2,\dots$ no two of which are carried to one
another by transport along a symmetry, the entities $\lambda\bar x\,.\,p_n$ of any
relational type lie in pairwise distinct orbits $O_n$ (the map
$p\mapsto\lambda\bar x\,.\,p$ is injective and commutes with transport), and the
set $S_A$ of $\bar\sigma$-tuples whose entry at a chosen argument place other than
$e$ lies in $O_n$ for some $n\in A$ is closed under transport by $G$. The constant
intension $d_A$ with value $S_A$ is symmetric and pinned down by $\varnothing$,
fixed by every arrow, and $A\mapsto d_A$ is injective; the carried relations and
powers are constant intensions whose values, sets of tuples of entities fixed by
every arrow, are closed under $G$. So the family is a carried separated continuum.

Thus in such a model the instances at $e$, $t$ and $e^mt$ are vacuous and the
others hold by fixed entities. That the instance at $t$ is vacuous here although
the propositions are infinitely many, and although the type $tt$ carries a real
number structure, is the informative point: the symmetric propositions are
countably many and no successor relation on infinitely many of them is finitely
supported.

**Several objects.** The same goes through object by object. If no reachable
object has a real number structure at $e$, $t$ or $e^mt$ (Lemma 6 at the objects
with symmetries and finite pins, finiteness at the others), and from every
reachable object one can reach an object $U$ with a sequence of propositions in
pairwise distinct orbits under its symmetry group $G_U$, then the codomain-only
intensions with value $S^U_A$ at the arrows into such $U$, and empty elsewhere,
are a carried separated continuum at each remaining type.

**A failure.** Lemma 6 also refutes an instance. In the two-object model whose
root carries finite pins and whose second object carries the improper ideal
(`symmetric-two-object-unpinned`), the second object has a real number structure
of propositions: the propositions "the arrow's range has a finite size in $A$"
are symmetric and fixed by every permutation, and without pins any set of tuples
of them is the extension at the identity of a symmetric relation. The root has
none, by Lemma 6. The consequent of the instance at $t$ asks for a structure that
is actually a real number structure, so the instance fails.

## 7. What the withdrawn arguments proved, and what is recorded now

Each withdrawn argument built a carried separated continuum at one type ($tt$,
$et$, or the type of its condition) out of codomain-only or constant intensions;
by §4 and §6 the same construction works at every relational type whose argument
tuples are rich enough, and the represented powers go with it. The base types and
the types $e^kt$ over finitely many individuals are where it does not reach: there
the instance is vacuous, or needs a recurrent colouring, or fails.

The general arguments recorded from this note:

| Argument | Conditions | Verdict |
| --- | --- | --- |
| `analytic-necessitism-recurrent-colouring` | a recurrent colouring with its carried entities in the domain; type $e$ settled as in §3 | holds |
| `analytic-necessitism-countable-propositions-one-individual` | codomain intensions; countably many propositions everywhere; one individual | holds |
| `analytic-necessitism-countable-propositions-and-individuals` | codomain intensions; countably many propositions and individuals everywhere | holds |
| `analytic-necessitism-finitely-many-arrows-fixed-individuals` | full; finitely many arrows everywhere; fixed individuals | holds |
| `analytic-necessitism-symmetric-few-fixed-entities` | one object, symmetric, invariant codomain intensions; few fixed entities at $e$, $t$, $e^mt$; a sequence of propositions in distinct orbits | holds |
| `analytic-necessitism-invariant-codomain-intensions` | invariant codomain intensions; no real number structure at $e$, $t$, $e^mt$ anywhere; sequences of propositions in distinct orbits within reach | holds |
| `analytic-necessitism-no-real-number-structure-of-propositions` | a real number structure of propositions possible; none at the evaluation object | fails |
| `analytic-necessitism-propositions-collapsed-after-an-arrow` | an arrow with finitely many transports of propositions; a real number structure of propositions possible | fails |
