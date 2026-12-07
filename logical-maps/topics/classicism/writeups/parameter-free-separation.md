# A pure term with the coding property

This write-up proves that the closed pure term $C$ of type $t\to t\to t$ defined below has the
[[coding-property|coding property]] for Classicism, in every signature: whenever $A$ and $B$ are
closed sentences such that $\vdash\Box(A\to\exists pq.\,C(p,q))$ and $B$ is consistent, the
conjunction of
$$
\exists q\,.\,C(A,q)\land\Diamond(q\land B) \tag{$\Phi$}
$$
and
$$
\forall pq.\,C(p,q)\to\Box(q\to p=A) \tag{$\Psi$}
$$
is consistent. Read $C(p,q)$ as "$p$ is a *code* under the *flag* $q$". $(\Phi)$ says that $A$
itself is a code, under a flag compatible with $B$. $(\Psi)$ says that every code is $A$ at every
world of its flag.

The coding property is Cian Dorr's reformulation (5 December 2026) of an argument by Claude
Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026. This construction (single
recorders, an anchor pair, old worlds and code singled out by maximality and minimality, WhenNext) was
worked out by Cian Dorr with Claude Opus 5.5 (Anthropic), 5 December 2026.

*Status.* A paper proof. Unlike the earlier design, this one has not been checked by brute force.
Nothing here has been formalized in Lean or independently read.

**Plan.** Given a model in which $B$ is true somewhere, we build a larger model whose shape
records the proposition that $A$ expresses in the old model, in a way that $C$ can read. Below each
world where $A$ is true we put a *recorder*. Below every old world we put an *anchor pair*, which
see one another and the old worlds, and a new root which sees everything. The first section defines the model,
$\mathfrak O\langle A\rangle$. The second defines $C$ and says what each part does in
$\mathfrak O\langle A\rangle$; the third proves those claims; the fourth proves the coding property.

## The model $\mathfrak O\langle A\rangle$

### Modal models

All the models in this proof are [[modal-model|modal models]]: action models with at most one
arrow between any two objects, whose arrows we identify with their targets, the *worlds*. We write
$x\le y$, "$y$ is possible from $x$" or "$y$ is above $x$", when there is an arrow from $x$ to $y$.
So a proposition at $x$ is a set of worlds above $x$, an entity of type $\bar\sigma t$ at
$x$ is a set of tuples $\langle\bar y,y\rangle$ with $y\ge x$ and $\bar y$ entities at $y$
([[tagged-tuples]]), and transport to $x'\ge x$ is restriction to the tuples with $y\ge x'$.

### Lower extensions

The construction adds new worlds below the worlds of a given model. We first describe the general
form of such an extension.

> **Definition (lower extension).** Let $\mathfrak O$ be a modal model in a signature $\Sigma$
> with distinguished world $w$, every world of which is above $w$; call its worlds the *old* worlds. A *lower
> extension* of $\mathfrak O$ consists of a set of *new* worlds, a preorder $\le$ on the old and new
> worlds together, and a *source* map $\operatorname{src}$ from new worlds to old ones (extended to
> old worlds by $\operatorname{src}(x)=x$), such that:
>
> - (L1) on old worlds $\le$ is the order of $\mathfrak O$, and no new world is above an old one;
> - (L2) if $v$ is new and $x$ old, then $v\le x$ iff $\operatorname{src}(v)\le x$;
> - (L3) if $v\le x$ then $\operatorname{src}(v)\le\operatorname{src}(x)$;
> - (L4) there is a new world $\widehat w$ below every world, with $\operatorname{src}(\widehat w)=w$.
>   It is the distinguished world of the extension.
>
> The entities are as follows.
>
> - *Individuals.* The individuals at a world $v$ are those at $\operatorname{src}(v)$. Transport
>   along $v\le x$ is the transport of $\mathfrak O$ along $\operatorname{src}(v)\le\operatorname{src}(x)$
>   (well defined by (L3), and functorial).
> - *Relational types.* At an old world the domains are those of $\mathfrak O$. At a new world $v$,
>   an intension $X$ of type $\bar\sigma t$ is in the domain iff its *old part*
>   $X^\circ\coloneqq\{\langle\bar y,y\rangle\in X: y\text{ old}\}$ is in the domain of
>   $\operatorname{src}(v)$ in $\mathfrak O$. (By (L2) the old worlds above $v$ are exactly the
>   worlds above $\operatorname{src}(v)$, so $X^\circ$ is an intension at
>   $\operatorname{src}(v)$.) 
> - *Constants*, at $\widehat w$. An individual constant keeps its old denotation. A relational
>   constant denotes the entity whose old part is its old denotation and which holds of nothing at
>   new worlds.

So what an entity does at new worlds is unconstrained, and its old part fixes everything that
happens on stepping up to old worlds.

> **Lower Extension Lemma.** A lower extension $\mathfrak O'$ of a model $\mathfrak O$ of
> Classicism is a model of Classicism, and:
>
> - (a) at an old world, every term, under an assignment of entities at that world, denotes what it
>   denotes in $\mathfrak O$. In particular every closed sentence has the same truth value at an
>   old world in $\mathfrak O'$ as in $\mathfrak O$;
> - (b) at a new world $v$, the old part of what a term denotes under an assignment $g$ is what it
>   denotes in $\mathfrak O$ at $\operatorname{src}(v)$ under $g^\circ$, the assignment of old parts
>   (individuals unchanged).

*Proof.* The domains are closed under transport. Transport to an old $x\ge v$ restricts $X$ to the
worlds above $x$, which is the transport of $X^\circ$ along $\operatorname{src}(v)\le x$. Transport
to a new $x\ge v$ has as old part the transport of $X^\circ$ along
$\operatorname{src}(v)\le\operatorname{src}(x)$, by (L2) and (L3). (a) holds because the worlds above
an old world are old (L1), with the structure and domains of $\mathfrak O$. For (b), in any action
model a term's denotation transported to $y$ is its denotation at $y$ under the transported
assignment. So the tuples of the denotation tagged with an old $y\ge v$ are those of the term's
denotation at $y$. By (a) that is its denotation in $\mathfrak O$ at $y$ under $g^\circ$
transported to $y$, and these tuples together make up the denotation in $\mathfrak O$ at
$\operatorname{src}(v)$. By (b), what a term denotes at a new world has an admitted old part, so it is
admitted. So every term denotes, and action models are models of Classicism. $\square$

The Lean formalization of the earlier unary proof proves this in general, for any category of new
worlds projecting onto the old ones (`Classicism.Meta.StrongPossibility.Layers.isModel`). The
construction resembles a coalesced sum (*Classicism*, Definition E.2) at each new world.

The following consequences for propositions will be used repeatedly. Let $v$ be a new world.

- (P1) A set of worlds above $v$ is a proposition at $v$ iff its old worlds form a proposition at
  $\operatorname{src}(v)$. So every set of new worlds above $v$ is a proposition at $v$, and so is
  the singleton of each new world above $v$.
- (P2) The old parts of the propositions at $v$ are exactly the propositions at
  $\operatorname{src}(v)$.
- (P3) The set $\mathbf o$ of old worlds is a proposition at $\widehat w$: its old part is $\top$.

### No-return worlds

Write
$$
\operatorname{AW}n\coloneqq n\land\forall r\,.\,r\to\Box(n\to r)
$$
for "$n$ is an *actual-world proposition*": $n$ is true, and it entails every truth. Then
$$
\mathrm{NoReturn}\coloneqq\exists n\,.\,\operatorname{AW}n\land\Box(\Diamond n\to n).
$$
The second conjunct says that a world from which an $n$-world is possible is already an $n$-world:
once one has left the actual world, there is no way back to it. A world where $\mathrm{NoReturn}$
holds is a *no-return world*. The witness $n$ is unique, since two actual-world propositions entail
each other. On the map, $\mathrm{NoReturn}$ is the principle [[vanishing-actuality|Vanishing Actuality]].

**Notation.** For a no-return world $z$, write $\mathbf n_z$ for the witness, the actual-world
proposition of $z$: the smallest proposition at $z$ that is true at $z$. If the singleton $\{z\}$
is a proposition at $z$, then $\mathbf n_z=\{z\}$, and $z$ is a no-return world iff no other world
that it sees sees it back. But in general $\{z\}$ need not be a proposition at $z$. Then $\mathbf n_z$
also contains the worlds that $z$ sees that no proposition at $z$ tells apart from it. The old worlds
of the construction come from an arbitrary model, so the proof works with $\mathbf n_z$ and never
assumes that it is a singleton. Three facts about it are used:

- (N1) $\mathbf n_z$ is true at $z$;
- (N2) a proposition at $z$ is true throughout $\mathbf n_z$ if it is true at $z$, and false
  throughout $\mathbf n_z$ if it is false at $z$;
- (N3) a world above $z$ from which an $\mathbf n_z$-world is possible is itself an
  $\mathbf n_z$-world.

(N1) and (N3) are the two conjuncts of $\mathrm{NoReturn}$. For (N2), $\mathbf n_z$ entails every
truth at $z$; apply this to the proposition or to its negation.

### The construction

> **Definition.** Let $\mathfrak O$ be a modal model with distinguished world $w$, every world
> of which is above $w$. Let $A$ be a closed sentence such that $\Box(A\to\mathrm{NoReturn})$ is
> true at $w$. Write $[\![A]\!]$ for the set of old worlds at which $A$ holds; they are all
> no-return worlds. $\mathfrak O\langle A\rangle$ is the lower extension of $\mathfrak O$ with
> these new worlds:
>
> - a **recorder** $r_z$ for each $z\in[\![A]\!]$, with source $z$;
> - two **anchors** $a_1$ and $a_2$, with source $w$;
> - the **root** $\widehat w$, also with source $w$.
>
> The order adds to that of $\mathfrak O$:
>
> - $r_z\le x$ for every old $x\ge z$;
> - $a_i\le x$ for every old $x$, and $a_1\le a_2$, $a_2\le a_1$;
> - $\widehat w\le x$ for every world $x$;
>
> together with the reflexive pairs.

(L1)–(L4) are immediate. So one can step up from the root to the anchors and the recorders, from
the anchors to each other and to every old world, and from a recorder to its source and the old
worlds above it. One can never step down to a new world from an old one, or from a recorder or
anchor to the root. The record is the set of worlds with a recorder below them, which is $[\![A]\!]$. The
anchors are put in to mark the old layer: they are the only pair of distinct worlds that see each other and
from which every old world is visible. Note that $\widehat w$ is a no-return world, since its domain includes
its singleton and no other world sees it.

## The term $C$

We define $C$ so that, at $\widehat w$, $C(\mathbf p,\mathbf q)$ holds iff $\mathbf q$ is the set
$\mathbf o$ of old worlds and $\mathbf p$ agrees with $A$ on the old worlds. Since the old part of
$\mathfrak O\langle A\rangle$ is $\mathfrak O$, this gives $(\Psi)$ at $\widehat w$. It also gives
$(\Phi)$ there, as long as $B$ holds at some old world.

$C$ is the conjunction of three parts:
$$
C\coloneqq\lambda p\,q\,.\,\mathrm{NoReturn}\land\operatorname{Old}(q)\land\operatorname{Fits}(p,q).
$$
$\mathrm{NoReturn}$ is there for the sake of the hypothesis $\vdash\Box(A\to\exists pq.\,C(p,q))$.
Given this conjunct, the hypothesis implies that $A$ is true only at no-return worlds, which is
where recorders can read their sources. In the formulas below, $q$ is a parameter, intuitively to be
read as "an old world is actualized".

**The anchors.**
$$
\operatorname{Anchor}(q)\coloneqq\neg q\;\land\;\neg\operatorname{AW}(\neg q)\;\land\;\forall r\,.\,r\to\Box(\neg q\to\Diamond r).
$$
$\operatorname{Anchor}(q)$ is true at a world $x$ under three conditions: $x$ is not a $q$-world; it
sees some other non-$q$-world, at which some proposition true at $x$ is false; and every
non-$q$-world that $x$ sees can see $x$ back. In $\mathfrak O\langle A\rangle$,
$\operatorname{Anchor}(\mathbf o)$ is true exactly at the two anchors (Kinds Lemma).

**The old worlds.**
$$
\operatorname{Seen}(q)\coloneqq\forall y\,.\,\Box\bigl(\operatorname{Anchor}(q)\to\Box(q\to y)\bigr)\to\Box(q\to y),
$$
$$
\operatorname{Old}(q)\coloneqq\operatorname{Seen}(q)\land\forall q'\,.\,\operatorname{Seen}(q')\to\Box(q'\to q).
$$
$\operatorname{Seen}(q)$ says that every visible $q$-world lies above some visible world that is an
anchor relative to $q$. (Literally: a proposition that holds at every $q$-world seen by some
visible $q$-anchor holds at every visible $q$-world.) $\operatorname{Old}(q)$ says that $q$ is the
weakest such proposition. At $\widehat w$, $\mathbf o$ satisfies $\operatorname{Seen}$, since the
anchors see every old world. And no proposition satisfying $\operatorname{Seen}$ is true at a new
world, because no new world is seen by an anchor relative to a proposition true at it. So $\mathbf o$
is the only proposition satisfying $\operatorname{Old}$ at $\widehat w$ (Old Worlds Lemma).

**Reading a source.**
$$
\operatorname{WhenNext}(q,p)\coloneqq\forall y\,.\,\Diamond(q\land y)\to\Diamond(q\land p\land\Diamond y).
$$
$\operatorname{WhenNext}(q,p)$ says that every $q$-possibility can be reached from a visible
$q\land p$-world. (The label is suggested by tense logic. Read $\Diamond$ as "at some later time",
and take time to be discrete and linear. Then it says that the next $q$-time is a $p$-time.) At a
recorder, the visible old worlds are its source $z$ and the worlds above it. If $p$ is true at $z$,
then $z$ is the required world. If not, no $q\land p$-world reaches back to $z$, since $z$ is a
no-return world. So $\operatorname{WhenNext}(\mathbf o,\mathbf p)$ holds at a recorder iff $\mathbf p$ is
true at its source (WhenNext Lemma). This is why records are kept only at no-return worlds:
elsewhere, a recorder would have no way to tell its source from the other worlds its source sees.

**The code.**
$$
\operatorname{Recorder}(q)\coloneqq\operatorname{AW}(\neg q),
$$
$$
\operatorname{Fits}(p,q)\coloneqq
\Box\bigl(\operatorname{Recorder}(q)\to\operatorname{WhenNext}(q,p)\bigr)\;\land\;
\forall p'\,.\,\Box\bigl(\operatorname{Recorder}(q)\to\operatorname{WhenNext}(q,p')\bigr)\to\Box(q\land p\to p').
$$
$\operatorname{Recorder}(q)$ is true at a non-$q$-world that sees no other non-$q$-world, except
worlds that no proposition there tells apart from it. When $q$ is $\mathbf o$, that is true exactly
at the recorders (Kinds Lemma). $\operatorname{Fits}(p,q)$ says that $p$ is true at the source of
every recorder, and that it is the strongest proposition, within $q$, with that property. So
$\operatorname{Fits}(\mathbf p,\mathbf o)$ says that $\mathbf p$ agrees with $A$ on the old worlds
(Code Lemma).

## Lemmas

In this section $\mathfrak O\langle A\rangle$ is as defined above. Recall that singletons of new
worlds are propositions (P1).

> **Kinds Lemma.** $\operatorname{Recorder}(\mathbf o)$ holds exactly at the recorders, and
> $\operatorname{Anchor}(\mathbf o)$ exactly at the anchors.

*Proof.* Both require $\neg\mathbf o$, so neither holds at an old world. A recorder $r_z$ sees no
non-$\mathbf o$-world but itself, so $\operatorname{AW}(\neg\mathbf o)$ holds there, and
$\operatorname{Anchor}(\mathbf o)$ fails. At $a_1$, $\{a_1\}$ is true and is false at $a_2$, a
non-$\mathbf o$-world that $a_1$ sees, so $\operatorname{AW}(\neg\mathbf o)$ fails. The
non-$\mathbf o$-worlds that $a_1$ sees are $a_1$ and $a_2$, which both see $a_1$, so
$\operatorname{Anchor}(\mathbf o)$ holds. Likewise for $a_2$. At $\widehat w$, $\{\widehat w\}$ is true
and is false at $a_1$, which does not see $\widehat w$. That falsifies both
$\operatorname{AW}(\neg\mathbf o)$ and the third conjunct of $\operatorname{Anchor}(\mathbf o)$.
$\square$

> **WhenNext Lemma.** Let $z\in[\![A]\!]$. A proposition $\mathbf p$ at $r_z$ satisfies
> $\operatorname{WhenNext}(\mathbf o,\mathbf p)$ there iff $\mathbf p$ is true at $z$.

*Proof.* The $\mathbf o$-worlds that $r_z$ sees are $z$ and the old worlds above it, and $z$ is a
no-return world.

*If.* Let $\Diamond(\mathbf o\land\mathbf y)$ be true at $r_z$: $\mathbf y$ is true at some old $x\ge z$.
Then $z$ is a visible $\mathbf o\land\mathbf p$-world at which $\Diamond\mathbf y$ is true.

*Only if.* Suppose $\mathbf p$ is false at $z$. Let $\mathbf y$ be a proposition at $r_z$ whose old
part is $\mathbf n_z$ (P2). Then $\Diamond(\mathbf o\land\mathbf y)$ is true at $r_z$, by (N1). Suppose
$x$ is a visible $\mathbf o\land\mathbf p$-world at which $\Diamond\mathbf y$ is true. Then $x$ is above
$z$ and sees an $\mathbf n_z$-world, so $x$ is an $\mathbf n_z$-world (N3). The transport of $\mathbf p$ to
$z$ is false at $z$, so it is false throughout $\mathbf n_z$ (N2), and so at $x$. So there is no
such $x$, and $\operatorname{WhenNext}(\mathbf o,\mathbf p)$ fails. $\square$

> **Old Worlds Lemma.** At $\widehat w$, $\operatorname{Old}(\mathbf q)$ holds iff $\mathbf q=\mathbf o$.

*Proof.* $\operatorname{Seen}(\mathbf o)$ holds at $\widehat w$, since $a_1$ is an anchor relative to
$\mathbf o$ (Kinds Lemma) and sees every old world. It remains to show that if
$\operatorname{Seen}(\mathbf q)$ holds at $\widehat w$, no new world $x$ is a $\mathbf q$-world. Let
$\mathbf y$ be the proposition true everywhere except at $x$ (P1). If no anchor relative to $\mathbf q$
sees $x$, then $\Box(\operatorname{Anchor}(\mathbf q)\to\Box(\mathbf q\to\mathbf y))$ holds at $\widehat w$,
so $\operatorname{Seen}(\mathbf q)$ gives $\Box(\mathbf q\to\mathbf y)$, and $x$ is not a
$\mathbf q$-world. So suppose $x$ is a $\mathbf q$-world. We show that no world that sees $x$ is an
anchor relative to $\mathbf q$. $x$ itself is not, since an anchor is a non-$\mathbf q$-world.

- $\widehat w$ is never an anchor. No other world sees it, so the third conjunct of
  $\operatorname{Anchor}$, applied to $\{\widehat w\}$, makes $\widehat w$ the only
  non-$\mathbf q$-world in sight. Then $\operatorname{AW}(\neg\mathbf q)$ holds there. This settles
  $x=\widehat w$, and $x=r_z$, which only $\widehat w$ and $r_z$ see.
- $x=a_1$ (likewise $a_2$). The worlds that see it are $\widehat w$, $a_1$ and $a_2$, so only $a_2$
  remains. For $\operatorname{Anchor}(\mathbf q)$ at $a_2$, every non-$\mathbf q$-world in sight must
  see $a_2$. No old world does, so all old worlds are $\mathbf q$-worlds. Then $a_2$ sees no
  non-$\mathbf q$-world but itself, so $\operatorname{AW}(\neg\mathbf q)$ holds there and
  $\operatorname{Anchor}(\mathbf q)$ fails.

So $\mathbf o$ is the weakest proposition satisfying $\operatorname{Seen}$ at $\widehat w$, and the
only one satisfying $\operatorname{Old}$. $\square$

> **Code Lemma.** At $\widehat w$, $\operatorname{Fits}(\mathbf p,\mathbf o)$ holds iff $\mathbf p$
> agrees with $A$ on the old worlds: the old worlds at which $\mathbf p$ is true are exactly those in
> $[\![A]\!]$.

*Proof.* By the Kinds Lemma, the worlds where $\operatorname{Recorder}(\mathbf o)$ holds are the
recorders, whose sources are the worlds in $[\![A]\!]$. So, by the WhenNext Lemma,
$\Box(\operatorname{Recorder}(\mathbf o)\to\operatorname{WhenNext}(\mathbf o,\mathbf p'))$ says at
$\widehat w$ that $\mathbf p'$ is true throughout $[\![A]\!]$. So $\operatorname{Fits}(\mathbf p,\mathbf o)$
says two things:

1. $\mathbf p$ is true throughout $[\![A]\!]$;
2. every old $\mathbf p$-world is a $\mathbf p'$-world, for every $\mathbf p'$ true throughout $[\![A]\!]$.

If $\mathbf p$ agrees with $A$ on the old worlds, both hold. Conversely, let $\mathbf A$ be what $A$
denotes at $\widehat w$. By the Lower Extension Lemma its old worlds are exactly $[\![A]\!]$.
Applied to $\mathbf p'\coloneqq\mathbf A$, the second clause puts every old $\mathbf p$-world in
$[\![A]\!]$. $\square$

## The coding property

> **Theorem.** $C$ has the coding property for Classicism, in every signature $\Sigma$: if $A$ and
> $B$ are closed sentences of $\Sigma$ such that $\vdash\Box(A\to\exists pq.\,C(p,q))$ and $B$ is
> consistent, then $(\Phi)\land(\Psi)$ is true at the distinguished world of some model of
> Classicism in $\Sigma$.

*Proof.* We may assume that $\Sigma$ is countable, since $A$ and $B$ contain only finitely many
constants. Classicism is complete for [[modal-model|modal models]] (Bacon's Theorem 18.4; its canonical
model, Definition 18.8, is formalized in the map's Lean library as `Classicism.Completeness`). So $B$ is true at the distinguished world $w$
of some modal model $\mathfrak O$ in $\Sigma$, which we restrict to the worlds above $w$. Since
$C$ entails $\mathrm{NoReturn}$, the hypothesis on $A$ makes $\Box(A\to\mathrm{NoReturn})$ true at
$w$. So $\mathfrak O\langle A\rangle$ is defined, and it is a model of Classicism (Lower Extension
Lemma). At its root $\widehat w$:

- *$(\Phi)$.* $\mathrm{NoReturn}$ holds at $\widehat w$, $\operatorname{Old}(\mathbf o)$ holds by the
  Old Worlds Lemma, and $\operatorname{Fits}(\mathbf A,\mathbf o)$ holds by the Code Lemma, where
  $\mathbf A$ is what $A$ denotes there. So $C(A,\mathbf o)$ holds. And $B$ is true at the old world
  $w$, so $\Diamond(\mathbf o\land B)$ holds.
- *$(\Psi)$.* If $C(\mathbf p,\mathbf q)$ holds, then $\mathbf q=\mathbf o$ and $\mathbf p$ agrees with $A$
  on the old worlds. The worlds above an old world are old. So at every $\mathbf o$-world, the
  transport of $\mathbf p$ is the proposition that $A$ denotes there, i.e. $\mathbf p=A$. $\square$

## Extensions of Classicism

The proof used two facts about Classicism: it is complete for modal models, and
$\mathfrak O\langle A\rangle$ is a model whenever $\mathfrak O$ is. The lemmas do not mention the
logic. So:

> **Theorem.** Let $T$ extend Classicism, and suppose $T$ is the theory of a class of modal
> models with a distinguished world that is closed under $\mathfrak O\mapsto\mathfrak O\langle A\rangle$.
> Then $C$ has the coding property for $T$.

Here the theory of a class of models with distinguished worlds is the set of sentences true at the
distinguished world of each of them. Every theory extending Classicism is the theory of the class
of modal models with a distinguished world at whose distinguished world it is true (Bacon,
Theorem 18.4, for countable signatures). So the hypothesis usually comes down to this: *the
construction preserves the truth of $T$ at the distinguished world.*

Each new world takes its entities from an old world, its source, with arbitrary values added at
the new worlds. This is also how the root of a coalesced sum is made. So a principle whose
preservation under coalesced sums is proved by looking at the root will usually be preserved here,
by the same proof. The differences are that a new world here has one source, not many, and that
new worlds can see other new worlds: the root sees the anchors and the recorders, and the two
anchors see each other.

**Theories not closed under necessitation.** The proof looks at $T$ only at the distinguished
worlds, except for the hypothesis on $A$, which is why the coding property states it with a
$\Box$. Alternatively, apply the theorem to $T^\Box$. This is often the easier route when $T^\Box$
is a theory already dealt with. Suppose $T=N+A_0$, where $N$ is closed under necessitation, and
suppose that below any model of $N$ one can put a new world at which $A_0$ holds, so that the
result is again a model of $N$. Then $T^\Box=N$. For if $\nvdash_N P$, take a model of $N$ at whose
distinguished world $P$ fails and put such a world below it: $A_0$ holds there and $\Box P$ does
not, so $\nvdash_T\Box P$.
