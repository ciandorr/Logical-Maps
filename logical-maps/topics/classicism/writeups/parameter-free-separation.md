# A pure term with the separation property

This write-up proves [[parameter-free-separation]]: the closed pure term $Q$ defined below, of
type $(t\to t)\to t$, has the [[separation-property|separation property]] for Classicism, in
every signature:
$$
\text{if }\vdash QG=QR_Q,\ \text{then }\vdash G(QR_Q). \tag{S}
$$
Here $R_Q$ is the Russell–Myhill property of $Q$ ([[russell-myhill-theorem]]). The term and its model are
due to Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 28 November 2026; the text is adapted
from an exposition written with Cian Dorr's edits.

*Status.* A paper proof. The Kinds, Code and No Fake Flags Lemmas have been checked by brute
force on 46 small finite models with full propositional domains. Nothing here has been formalized
in Lean or independently read.

The last section states when the same $Q$ has it for extensions of Classicism.

The proof is by contraposition. Suppose $\nvdash G(QR_Q)$. Then some model of Classicism has a world where $G(QR_Q)$ is false. From it we build a larger model, by adding new worlds above the old ones, including a new root world. At the new root, $QG$ is true and $QR_Q$ is false. So $QG=QR_Q$ is not a theorem.

So $Q$ has to be a term whose value at the root of such a model reports whether its argument fails of the diagonal $QR_Q$ somewhere among the old worlds. And it has to do this without mentioning the diagonal, which is defined from $Q$. (S) will hold not because $Q$ "knows" the diagonal, but because for each failure of $G(QR_Q)$ we can build a model whose layout lets $Q$ find the diagonal, and lets it find nothing else.

The first section below defines $Q$, alongside a picture of the model, and says what each part of the definition is for. The second builds the model and proves the lemmas about it. The third proves (S).

## The term $Q$

The term is
$$
Q\coloneqq\lambda F^{tt}\,.\,\mathrm{NoReturn}\;\land\;\exists a^t\,.\,\operatorname{Flag}(a)\land\exists p^t\,.\,\operatorname{Code}(p;a)\land\Diamond(a\land\neg Fp).
$$
$\mathrm{NoReturn}$ is a closed sentence, defined just below. $\operatorname{Flag}(a)$ and $\operatorname{Code}(p;a)$ are formulas with the free variables shown. Their definitions will be postponed until after we have presented the model they are designed for and of what they have to do there. All three are pure. So $Q$ is a closed pure term, and a term of every signature. It mentions no type but $t$ and those built from it.

### NoReturn

Write
$$
\operatorname{AW}p\coloneqq p\land\forall q\,.\,q\to\Box(p\to q)
$$
for "$p$ is an actual-world proposition": $p$ is true, and it entails every truth. Then
$$
\mathrm{NoReturn}\coloneqq\exists p\,.\,\operatorname{AW}p\land\Box(\Diamond p\to p).
$$
The second conjunct says that any world from which a $p$-world is possible is already a $p$-world: once one has left the actual world, there is no way back to it. Call a world where $\mathrm{NoReturn}$ holds a *no-return world*. The witness $p$ is unique, since two actual-world propositions entail each other.

**Notation.** For a no-return world $z$, write $\mathbf n_z$ for this witness, the actual-world proposition of $z$. It is the smallest proposition at $z$ that is true at $z$. If the singleton $\{z\}$ is a proposition at $z$, then $\mathbf n_z$ is $\{z\}$, and $z$ is a no-return world iff no other world that it sees sees it back. That is the case in a full model, and at every new world of the construction below. But in general $\{z\}$ need not be a proposition at $z$, and then $\mathbf n_z$ contains other worlds as well: worlds that no proposition at $z$ tells apart from $z$. The old worlds of the construction come from an arbitrary model, so the proof works with $\mathbf n_z$ and never assumes that it is a singleton.

Note that $\mathrm{NoReturn}$ is equivalent in Classicism to the conjunction of two principles on the map, [[actuality|Actuality]] and [[truths-are-nd-necessary|Truths are ND-necessary]] ($\forall p\,.\,p\to\Box_{\ne}p$).

- *From $\mathrm{NoReturn}$.* $\operatorname{AW}p$ is what Actuality asks for. And if $r$ is true then $p$ is a truth with $\Box(\Diamond p\to r)$, since $\Diamond p$ entails $p$ and $p$ entails $r$. So $\Box_{\ne}r$.
- *To $\mathrm{NoReturn}$.* Let $\operatorname{AW}p$. Truths are ND-necessary, applied to the truth $p$, gives a truth $q$ with $\Box(\Diamond q\to p)$. Since $p$ entails $q$, $\Diamond p$ entails $\Diamond q$, so $\Box(\Diamond p\to p)$.

Since $\mathrm{NoReturn}$ is a conjunct of $QF$, every value of $Q$ is true only at no-return worlds. In particular the diagonal $QR_Q$ is.

### The model, and what $\operatorname{Flag}$ and $\operatorname{Code}$ have to do

(S) is proved by taking a model in which $G(QR_Q)$ fails somewhere and building from it a model with a world at which $QG$ is true and $QR_Q$ is false. Here is the construction in outline; the next section gives the details. (All the models in this proof are preorder models, i.e. action models with at most one arrow between any pair of objects, so we can speak simply of the worlds (objects) possible from a given world, and of the transport of an entity from one world to another.)

The input is a pointed preorder model $\mathfrak O$ whose distinguished world $w$ is a no-return world, together with a proposition $\mathbf q$ at $w$ that is true only at no-return worlds: the "proposition to be recorded". In the proof of (S), $\mathbf q$ will be what the diagonal $QR_Q$ denotes at $w$, and $G(QR_Q)$ will fail at some world of $\mathfrak O$. The output is a preorder model
$$
\mathfrak O\langle\mathbf q\rangle
$$
with three kinds of world:

- the **old worlds**: $w$ and the worlds of $\mathfrak O$ possible from it, unchanged;
- the **recorders**: above each old no-return world $z$ there is one recorder if $\mathbf q$ is true at $z$, and a pair of recorders if $\mathbf q$ is false at $z$. From a recorder above $z$ one can step down to $z$ and to every old world possible from $z$. The two recorders of a pair are possible from each other. Nothing else is possible from a recorder. Call $z$ the *source* of the recorders above it;
- the **root** $\widehat w$, from which every world is possible.

One can step down from the root to a recorder, and from a recorder to the old worlds below it. One can never step up. So the record of $\mathbf q$ at an old no-return world is whether it has one recorder above it or two. The other old worlds need no record, since $\mathbf q$ is false at them.

Let $\mathbf o$ be the set of old worlds. It is a proposition at $\widehat w$; call it the *genuine flag*. And call any proposition $\mathbf a$ a *flag* at a world where $\operatorname{Flag}(\mathbf a)$ holds.

Here is what $\operatorname{Flag}$ and $\operatorname{Code}$ have to do in $\mathfrak O\langle\mathbf q\rangle$. Each item is proved in the next section, under the name given.

1. **The genuine flag is a flag** (Kinds Lemma). $\operatorname{Flag}(\mathbf o)$ holds at $\widehat w$.
2. **The genuine flag has a code** (Code Lemma). $\mathbf q$ is a set of old worlds, and it is a proposition at $\widehat w$ as well as at $w$. $\operatorname{Code}(\mathbf q;\mathbf o)$ holds at $\widehat w$.
3. **No other flag does any harm** (No Fake Flags Lemma). If $\mathbf a$ is any flag at $\widehat w$ and $\mathbf p$ satisfies $\operatorname{Code}(\mathbf p;\mathbf a)$ there, then $\mathbf a$ holds only at old worlds, it is persistent, and at every world where it holds $\mathbf p$ has the truth value of $\mathbf q$.

**Given these, $Q$ does what is wanted.** The root $\widehat w$ is a no-return world. So for a closed term $G$, $QG$ holds at $\widehat w$ iff for some flag $\mathbf a$ and some $\mathbf p$ coded relative to it, $G$ is false of $\mathbf p$ at some $\mathbf a$-world.

- If $G$ is false of $\mathbf q$ at some old world, this condition holds: by 1 and 2, take the genuine flag $\mathbf o$, and the proposition to be recorded $\mathbf q$ (a set of old worlds, which is also a proposition in the domain of $\widehat w$).
- If the condition holds, then by 3 the $\mathbf a$-world in question is old, and $\mathbf p$ agrees with $\mathbf q$ there and at every world accessible from it. So $G$ is false of $\mathbf q$ at that old world.

So at $\widehat w$, $QG$ says that $G$ fails of $\mathbf q$ somewhere among the old worlds. (This is the Reading Lemma below.) Now let $\mathfrak O$ be a model in which $G$ fails of the diagonal $QR_Q$ in some world, and let $\mathbf q$ be whatever $QR_Q$ denotes at the root world of $\mathfrak O$. Then $QG$ is true at $\widehat w$, because $G$ fails of $\mathbf q$ at an old world. But $QR_Q$ is false at $\widehat w$: for it to hold, $R_Q$ would have to be false of $\mathbf q$ at some old world, but then $R_Q(QR_Q)$ would have to be false at that old world (since the transport of $\mathbf q$ to any old world is the denotation there of $QR_Q$), which can't happen since $R_Q(QR_Q)$ is a theorem of Classicism (the Russell-Myhill theorem). It follows that $QG \ne QR_Q$ holds at $\widehat w$, which is what's needed to establish (S).

### The definitions of $\operatorname{Flag}$ and $\operatorname{Code}$

In all of the formulas below $a$ is a parameter, intuitively to be read as "an old world is actualized".

**Finding the source.**
$$
\operatorname{Source}(p;a)\coloneqq\Diamond(a\land p)\;\land\;\forall y\,.\,\Diamond(a\land y)\to\Box\bigl(a\land p\to\Diamond y\bigr),
$$
$$
\operatorname{AtSource}(y;a)\coloneqq\exists p\,.\,\operatorname{Source}(p;a)\land\Diamond(a\land p\land y).
$$
$\operatorname{Source}(p;a)$ says that there is an accessible old world that is a $p$-world, and such that every old possibility is accessible from every old $p$-world. At a recorder above $z$, the accessible old worlds are $z$ and the worlds possible from it, and $\mathbf n_z$ meets this description. Nothing else does: a rival's worlds could all reach $\mathbf n_z$-worlds, and then, since there is no return to $\mathbf n_z$, they would be $\mathbf n_z$-worlds themselves. So at a recorder above $z$, $\operatorname{AtSource}(\mathbf p;\mathbf o)$ holds iff $\mathbf p$ is true at $z$ (the Source Lemma below).

This is why records are kept only at no-return worlds. Without $\mathbf n_z$, a recorder could ask whether $\mathbf p$ is true somewhere in its view, but not whether it is true at its source.

**One recorder or two?**
$$
\operatorname{Single}(a)\coloneqq\operatorname{AW}(\neg a)\;\land\;\exists p\operatorname{Source}(p;a),
$$
$$
\operatorname{Paired}(a)\coloneqq\neg a\;\land\;\neg\operatorname{AW}(\neg a)\;\land\;\bigl(\forall q\,.\,q\to\Box(\neg a\to\Diamond q)\bigr)\;\land\;\exists p.\,\operatorname{Source}(p;a),
$$
$$
\operatorname{Rec}(a)\coloneqq\operatorname{Single}(a)\lor\operatorname{Paired}(a).
$$
Given that the singleton of every new world is in its propositional domain, $\operatorname{AW}(\neg a)$ says 'the actualized world is a new world from which only old worlds are visible.  This is true at a recorder with no partner.

$\operatorname{Paired}(a)$ says that the actualized world is a new world, that some new world in sight differs from it, and that whatever is true here is possible at every new world in sight. That is true at a recorder with a partner: each of the two sees the other. It is false at the root, which sees recorders that cannot see it back.

**Flag.**
$$
\operatorname{Flag}(a)\coloneqq\neg a\;\land\;\Box(a\to\Box a)\;\land\;\neg\operatorname{Rec}(a)\;\land\;\forall y\,.\,\Box\bigl(\operatorname{Rec}(a)\to\Box(a\to y)\bigr)\to\Box(a\to y).
$$
The four conjuncts say:

1. We are not at an $a$-world.
2. $a$ is persistent.
3. We are not a recorder-world relative to $a$.
4. every $a$-world in sight lies in the view of some recorder relative to $a$. (Literally: a proposition that holds at every $a$-world that any recorder in sight sees holds at every $a$-world in sight.)

The fourth conjunct has two jobs. For the genuine flag $\mathbf o$ it has to be true at $\widehat w$, and it is, since the old root $w$ is a no-return world: $w$ therefore has a recorder, which sees every old world. For other propositions it is what keeps the new worlds out of the old layer. A proposition that counted a recorder as old would need another recorder to see it, and recorders see only themselves, their partners, and old worlds.

**Code.**
$$
\operatorname{Code}(p;a)\coloneqq
\Box\bigl(a\land p\to\mathrm{NoReturn}\bigr)\;\land\;
\Box\bigl(\operatorname{Single}(a)\to\operatorname{AtSource}(p;a)\bigr)\;\land\;
\Box\bigl(\operatorname{Paired}(a)\to\neg\operatorname{AtSource}(p;a)\bigr).
$$
The first conjunct says that, in the old layer, $p$ is true only at no-return worlds. The second says that $p$ is true at the source of every unpaired recorder, and the third that it is false at the source of every paired one. So in $\mathfrak O\langle\mathbf q\rangle$, $\operatorname{Code}(\mathbf q;\mathbf o)$ is true at the root: relative to the genuine flag, $\mathbf q$ itself meets all three conditions. Conversely, whatever meets them relative to any flag agrees with $\mathbf q$ wherever that flag holds. These are job descriptions 2 and 3.

A record is kept at every old no-return world, the ones where $\mathbf q$ is false as well as the ones it is true. That pins a candidate down at each such world separately. Under a flag other than the genuine one, further worlds may look like recorders. They can only add demands, which can make Code unsatisfiable but cannot make it true of the wrong $p$.

## The construction of $\mathfrak O\langle\mathbf q\rangle$

We now build $\mathfrak O\langle\mathbf q\rangle$, check that it matches the outline given above, and prove the lemmas. Let $\mathfrak O$ be a pointed preorder model of Classicism in a signature $\Sigma$, whose distinguished world $w$ is a no-return world, and let $\mathbf q$ be a proposition at $w$ that is true only at no-return worlds. The **old** worlds are the worlds of $\mathfrak O$ possible from $w$.

For an old no-return world $z$, three facts about $\mathbf n_z$ are used:

- (N1) $\mathbf n_z$ is true at $z$;
- (N2) a proposition at $z$ is true throughout $\mathbf n_z$ if it is true at $z$, and false throughout $\mathbf n_z$ if it is false at $z$;
- (N3) a world possible from $z$ from which an $\mathbf n_z$-world is possible is itself an $\mathbf n_z$-world.

(N1) and (N3) are the two conjuncts of $\mathrm{NoReturn}$. For (N2), $\mathbf n_z$ entails every truth at $z$; apply this to the proposition or to its negation.

### Worlds and individuals

The worlds are:

- the old worlds, with their arrows, individuals and entities exactly as in $\mathfrak O$;
- for each old no-return world $z$ at which $\mathbf q$ is true, one recorder $r_z$, with arrows $r_z\to r_z$ and $r_z\to z'$ for every old $z'$ possible from $z$;
- for each old no-return world $z$ at which $\mathbf q$ is false, two recorders $r_z$ and $r'_z$, with arrows from each to itself, to the other, and to every old $z'$ possible from $z$;
- the new root $\widehat w$, with an arrow to every world.

Call $z$ the *source* of the recorders above it, and $w$ the source of $\widehat w$. Every world possible from a new world is either new or an old world possible from its source.

The individuals at a new world are those at its source, and they are transported as from the source. Individuals play no part in what follows.

### Entities and constants

At an old world everything is as in $\mathfrak O$. At a new world $v$, as at every world, an entity of relational type $\vec\sigma t$ is an intension: it assigns to each world possible from $v$ a set of tuples of entities of types $\vec\sigma$ at that world. Deleting the values at the new worlds leaves an intension at the source of $v$, which we call the *lower part* of the original one. The rule is:

> At a new world, an intension belongs to the domain of type $\vec\sigma t$ iff its lower part belongs to the domain of type $\vec\sigma t$ at the source in $\mathfrak O$.

So the values at new worlds are unconstrained, and the lower part fixes everything that happens on stepping down. The following consequences for propositions will be used repeatedly:

- any set of new worlds possible from $v$ is a proposition at $v$, since its lower part is $\bot$. In particular the singleton of each new world is a proposition wherever that world is in sight;
- the lower parts of the propositions at a new world are exactly the propositions at its source.
- The genuine flag $\mathbf o$, the set of old worlds, is a proposition at $\widehat w$: its lower part is $\top$. It holds exactly at the old worlds.
- The root is a no-return world: $\{\widehat w\}$ is a proposition there (since its lower part is $\bot$), it is an actual-world proposition, and no other world sees $\widehat w$.

Constants are interpreted at $\widehat w$ as follows. An individual constant keeps its old denotation. A relational constant denotes the intension that is empty at every new world and whose lower part is its old denotation.

**This is a model of Classicism.** The values at new worlds are unconstrained, so whatever a term denotes there is admitted. The lower part of a term's denotation at a new world is what the term denotes at the source in $\mathfrak O$, which is admitted there. So every term denotes. The Lean formalization of the unary proof proves this in general, for any category of upper worlds projecting onto the old ones (`Classicism.Meta.StrongPossibility.Layers.isModel`); here the upper worlds are the root and the recorders, projecting to their sources. The construction resembles a coalesced sum (*Classicism*, Definition E.2) at each new world.

### The Source Lemma

Recall the definitions:
$$
\operatorname{Source}(p;a)\coloneqq\Diamond(a\land p)\land\forall y\,.\,\Diamond(a\land y)\to\Box\bigl(a\land p\to\Diamond y\bigr),\qquad
\operatorname{AtSource}(y;a)\coloneqq\exists p\,.\,\operatorname{Source}(p;a)\land\Diamond(a\land p\land y),
$$
and here is the statement to be proved:

> **Source Lemma.** Let $\rho$ be a recorder with source $z$. A proposition $\mathbf n$ at $\rho$ satisfies $\operatorname{Source}(\mathbf n;\mathbf o)$ there iff its lower part is $\mathbf n_z$. A proposition $\mathbf y$ at $\rho$ satisfies $\operatorname{AtSource}(\mathbf y;\mathbf o)$ there iff $\mathbf y$ is true at $z$.

The $\mathbf o$-worlds possible from $\rho$ are $z$ and the old worlds possible from it.

*Source, only if.* Let $\mathbf m$ be the lower part of $\mathbf n$, a proposition at $z$. By the first conjunct it is true somewhere. Let $\mathbf y$ be a proposition at $\rho$ with lower part $\mathbf n_z$. It is true at $z$ by (N1), so the second conjunct applies: every $\mathbf m$-world sees an $\mathbf n_z$-world, and so is an $\mathbf n_z$-world by (N3). So $\mathbf m$ lies inside $\mathbf n_z$. By (N2), $\mathbf m$ is true throughout $\mathbf n_z$ or false throughout it, and it is not false throughout. So $\mathbf m$ is $\mathbf n_z$.

*Source, if.* Suppose the lower part of $\mathbf n$ is $\mathbf n_z$. The first conjunct holds by (N1). For the second, let $\mathbf y$ be true at some old world possible from $\rho$. Then $\Diamond\mathbf y$ is true at $z$. Its lower part is a proposition at $z$, so by (N2) it is true throughout $\mathbf n_z$.

*AtSource.* By the first part, $\operatorname{AtSource}(\mathbf y;\mathbf o)$ says that $\mathbf y$ is true at some $\mathbf n_z$-world. By (N2) that holds iff $\mathbf y$ is true at $z$. $\square$

### The Kinds Lemma

> **Kinds Lemma.** $\operatorname{Single}(\mathbf o)$ holds exactly at the recorders without partners, $\operatorname{Paired}(\mathbf o)$ exactly at the recorders with partners, and $\operatorname{Flag}(\mathbf o)$ holds at $\widehat w$.

*Proof.* Both $\operatorname{Single}$ and $\operatorname{Paired}$ require $\neg\mathbf o$, so neither holds at an old world.

*A recorder $r_z$ with no partner.* The only $\neg\mathbf o$-world it sees is itself, so $\operatorname{AW}(\neg\mathbf o)$ holds. Some proposition satisfies $\operatorname{Source}$ there, by the Source Lemma. So $\operatorname{Single}(\mathbf o)$ holds, and $\operatorname{Paired}(\mathbf o)$ does not.

*A recorder $r_z$ with partner $r'_z$.* $\{r_z\}$ is true at $r_z$ and false at $r'_z$, which is a $\neg\mathbf o$-world it sees. So $\operatorname{AW}(\neg\mathbf o)$ fails. The $\neg\mathbf o$-worlds it sees are $r_z$ and $r'_z$, and both see $r_z$, so whatever is true at $r_z$ is possible at both. Some proposition satisfies $\operatorname{Source}$ there, as before. So $\operatorname{Paired}(\mathbf o)$ holds, and $\operatorname{Single}(\mathbf o)$ does not.

*The root.* Since $w$ is a no-return world it has a recorder $\rho$. $\rho$ is a $\neg\mathbf o$-world that $\widehat w$ sees, and $\{\widehat w\}$ is true at $\widehat w$ but neither true nor possible at $\rho$. So $\operatorname{AW}(\neg\mathbf o)$ fails at $\widehat w$, and so does the third conjunct of $\operatorname{Paired}$. So $\widehat w$ is not a recorder for $\mathbf o$. The first two conjuncts of $\operatorname{Flag}$ hold as noted above. For the fourth, $\rho$ sees every old world, so a proposition that holds at every old world $\rho$ sees holds at every old world. $\square$

### The Code Lemma

> **Code Lemma.** $\mathbf q$ is a proposition at $\widehat w$, and $\operatorname{Code}(\mathbf q;\mathbf o)$ holds there.

*Proof.* As a set of worlds, $\mathbf q$ contains only old worlds. So as an intension at $\widehat w$ it is false at every new world, and its lower part is the proposition $\mathbf q$ at $w$. Hence it is admitted at $\widehat w$. Recall that
$$
\operatorname{Code}(p;a)\coloneqq
\Box\bigl(a\land p\to\mathrm{NoReturn}\bigr)\land
\Box\bigl(\operatorname{Single}(a)\to\operatorname{AtSource}(p;a)\bigr)\land
\Box\bigl(\operatorname{Paired}(a)\to\neg\operatorname{AtSource}(p;a)\bigr).
$$
By the Kinds Lemma and the Source Lemma, with $\mathbf q$ for $p$ and $\mathbf o$ for $a$ the three conjuncts say, in turn:

- $\mathbf q$ is true at an old world only if it is a no-return world;
- $\mathbf q$ is true at the source of every recorder without a partner;
- $\mathbf q$ is false at the source of every recorder with a partner.

The first is the assumption on $\mathbf q$. The other two hold by the way the recorders were assigned: an old no-return world has one recorder if $\mathbf q$ is true at it, and two if $\mathbf q$ is false. $\square$

### The No Fake Flags Lemma.

> **No Fake Flags Lemma.** Let $\mathbf a$ be any flag at $\widehat w$, that is, any proposition for which $\operatorname{Flag}(\mathbf a)$ holds there, and let $\mathbf p$ satisfy $\operatorname{Code}(\mathbf p;\mathbf a)$ there. Then every world where $\mathbf a$ holds is an old world, and at every such world, $\mathbf p$ has the same truth value as $\mathbf q$.

By the second conjunct of $\operatorname{Flag}$, every world possible from an $\mathbf a$-world is an $\mathbf a$-world.

*No new world is an $\mathbf a$-world.* The root is not, by the first conjunct. Suppose a recorder $t$ is. Then so is its partner, if it has one. Let $\mathbf y$ be the proposition at $\widehat w$ that is false at $t$ and true everywhere else. The only worlds that see $t$ are $\widehat w$, $t$ and its partner. $\widehat w$ is not a recorder for $\mathbf a$, by the third conjunct. The other two are $\mathbf a$-worlds, and a recorder for $\mathbf a$ is a $\neg\mathbf a$-world. So no recorder for $\mathbf a$ sees $t$, and $\Box(\operatorname{Rec}(\mathbf a)\to\Box(\mathbf a\to\mathbf y))$ holds at $\widehat w$. But $\Box(\mathbf a\to\mathbf y)$ fails there, at $t$. That contradicts the fourth conjunct.

*$\mathbf p$ agrees with $\mathbf q$ at every $\mathbf a$-world.* Let $z$ be a no-return $\mathbf a$-world, and $\rho$ a recorder above it. The worlds possible from $\rho$ are recorders, which are not $\mathbf a$-worlds, and old worlds possible from $z$, which are. So the transport of $\mathbf a$ to $\rho$ is the transport of $\mathbf o$ to $\rho$: for everything said at $\rho$, the flag might as well be the genuine one. By the Kinds Lemma, $\rho$ satisfies $\operatorname{Single}(\mathbf a)$ if it has no partner and $\operatorname{Paired}(\mathbf a)$ if it has one. By the Source Lemma, $\operatorname{AtSource}(\mathbf p;\mathbf a)$ holds at $\rho$ iff $\mathbf p$ is true at $z$. So the second and third conjuncts of Code make $\mathbf p$ true at $z$ iff $\mathbf q$ is.

At an $\mathbf a$-world that is not a no-return world, $\mathbf p$ is false by the first conjunct of Code, and so is $\mathbf q$. $\square$

Whatever other worlds may satisfy $\operatorname{Single}(\mathbf a)$ or $\operatorname{Paired}(\mathbf a)$ played no part: they impose further conditions on $\mathbf p$, and the conclusion needs only the conditions imposed by the recorders we put there.

### The Reading Lemma

The foregoing lemmas tell us what it takes for $QG$ to be true at $\widehat w$.

> **Reading Lemma.** For every closed term $G$ of type $tt$ of $\Sigma$, $QG$ holds at $\widehat w$ iff $G$ is false of (the transport of) $\mathbf q$ at some old world.

*Proof.* $\mathrm{NoReturn}$ holds at $\widehat w$. So $QG$ is true there iff: for some $\mathbf a$ and $\mathbf p$ satisfying $\operatorname{Flag}(\mathbf a)$ and $\operatorname{Code}(\mathbf p;\mathbf a)$, there is an $\mathbf a$-world $z'$ at which $\mathbf p$ is not $G$.

*Only if.* By the No Fake Flags Lemma, $z'$ is old, and so is every world possible from it, since $\mathbf a$ holds at them all. At each of these $\mathbf p$ has the truth value of $\mathbf q$. So the transport of $\mathbf p$ to $z'$ is the transport of $\mathbf q$. $G$ is a closed term, so at old worlds it denotes what it denotes in $\mathfrak O$. So $G$ is false of $\mathbf q$ at $z'$.

*If.* Suppose $G$ is false of $\mathbf q$ at an old world $z'$. Take $\mathbf a:=\mathbf o$ and $\mathbf p:=\mathbf q$. $\operatorname{Flag}(\mathbf o)$ holds by the Kinds Lemma and $\operatorname{Code}(\mathbf q;\mathbf o)$ by the Code Lemma. $z'$ is an $\mathbf o$-world at which $G$ is false of $\mathbf q$. $\square$

## Proof of the separation property

Recall the statement: for any signature and any closed term $G$ of type $tt$ of it,
$$
\text{if }\vdash QG=QR_Q,\ \text{then }\vdash G(QR_Q). \qquad\text{(S)}
$$
We prove the contrapositive. Let $G$ be a closed term of type $tt$ of some signature $\Sigma$, and suppose $\nvdash G(QR_Q)$. We may assume that $\Sigma$ is countable, since $G$ contains only finitely many constants. Classicism is complete for preorder models. Bacon's canonical model, whose worlds are maximal consistent theories ordered by $V\le V'$ iff every $\Box p\in V$ has $p\in V'$ (*A Philosophical Introduction to Higher-order Logics*, Definition 18.8), is one. Its completeness is formalized in the map's Lean library (`Classicism.Completeness`). So there is a pointed preorder model $\mathfrak O_0$ in the signature $\Sigma$ at whose distinguished world $w_0$ $G(QR_Q)$ is false.

The construction asks for a distinguished world that is a no-return world, and $w_0$ may not be one. So first put one new world $w$ beneath $\mathfrak O_0$: every world of $\mathfrak O_0$ is possible from $w$, and an intension is admitted at $w$ iff its lower part is admitted at $w_0$. This is the same rule as before, and gives a model for the same reason. The worlds of $\mathfrak O_0$ are unchanged. $\{w\}$ is a proposition at $w$, it is an actual-world proposition, and no other world sees $w$. So $w$ is a no-return world. Call the result $\mathfrak O$.

Let $\mathbf q$ be the denotation of $QR_Q$ at $w$. It is true only at no-return worlds, as every value of $Q$ is. So $\mathfrak O\langle\mathbf q\rangle$ is defined. Apply the Reading Lemma twice:

- **with $G$:** $G$ is false of $\mathbf q$ at the old world $w_0$, so $QG$ holds at $\widehat w$;
- **with $R_Q$:** $R_Q(QR_Q)$ is a theorem ([[russell-myhill-theorem]]), so $R_Q$ is true of $\mathbf q$ at every old world, and $QR_Q$ fails at $\widehat w$.

So $QG$ and $QR_Q$ differ in truth value at $\widehat w$, as promised. $\mathfrak O\langle\mathbf q\rangle$ is a model of Classicism in the signature $\Sigma$, so $\nvdash QG=QR_Q$. This proves (S).

## Where each ingredient was used

- **The flag** lets the pure term $Q$ tell the old layer from the new worlds. It is quantified, because $Q$ has no argument to receive it.
- **$\mathrm{NoReturn}$** is used three times. It is a conjunct of $Q$, so the diagonal is true only at no-return worlds and records are needed only there. It lets a recorder ask about its source, through $\mathbf n_z$ (the Source Lemma). And the distinguished world of $\mathfrak O$ is made a no-return world, so that one recorder sees every old world.
- **One recorder or two** stores the records: whether an old no-return world has one recorder above it or two says whether the recorded proposition is true or false there.
- **Two-sided records** make a candidate answer to each old no-return world separately. This is what lets the No Fake Flags Lemma ignore whatever else a strange flag turns into a recorder.
- **The second and fourth conjuncts of $\operatorname{Flag}$** keep every flag's old layer closed under possibility and free of new worlds. The fourth works because no recorder is seen by a recorder other than itself and its partner.
- **The recorded proposition $\mathbf q$** is the only place where the diagonal enters the construction. $\mathfrak O\langle\mathbf q\rangle$ is defined for any $\mathbf q$ true only at no-return worlds, so nothing is circular.
- **The Russell–Myhill argument** is used again at the very end: $R_Q(QR_Q)$ is a theorem, which is what makes $QR_Q$ false at $\widehat w$.

## Extensions of Classicism

The proof of (S) above used three facts about Classicism:

1. it is complete for pointed preorder models;
2. putting one new world beneath a model gives a model;
3. $\mathfrak O\langle\mathbf q\rangle$ is a model whenever $\mathfrak O$ is.

The lemmas about $\mathfrak O\langle\mathbf q\rangle$ do not mention the logic at all. So:

> **Theorem.** Let $T$ extend Classicism, and suppose $T$ is the theory of a class of pointed preorder models that is closed under putting a new world beneath a model and under $\mathfrak O\mapsto\mathfrak O\langle\mathbf q\rangle$. Then $Q$ has the separation property for $T$. So, by [[separation-rules-out-explicit-models]], $\operatorname{Max}(T)$ has no explicit model.

Here the theory of a class of pointed models is the set of sentences true at the distinguished world of each of them. Every theory extending Classicism is the theory of the class of pointed preorder models at whose distinguished world it is true (Bacon, Theorem 18.4, for countable signatures). So the hypothesis usually comes down to this: *the two constructions preserve the truth of $T$ at the distinguished world.* It is the counterpart, for the present question, of Bacon's Theorem 18.5, which shows that a logic is coherent, meaning that $\operatorname{Max}(T)$ is consistent, when its models are closed under coalesced sums.

In both constructions every new world is of one kind. Its entities are those of an old world, its *source*, with arbitrary values added at the new worlds. This is also how the root of a coalesced sum is made. So a principle whose preservation under coalesced sums is proved by looking at the root will usually be preserved here, by the same proof. The differences are that a new world here has one source, not many, and that new worlds can see other new worlds: the root of $\mathfrak O\langle\mathbf q\rangle$ sees the recorders, and the two recorders of a pair see each other.

**Theories not closed under necessitation.** The proof above looks at $T$ only at the distinguished worlds, so the theorem does not require $T$ to be closed under necessitation. When it is not, there are two ways to use the theorem.

- *Apply it to $T$.* The axioms of $T$ that are not necessitated must then hold at the two new distinguished worlds: the world put beneath, and the root of $\mathfrak O\langle\mathbf q\rangle$. This gives (S) for $T$, which is what Theorem 1 asks for.
- *Apply it to $T^\Box$.* This gives (S) for $T^\Box$, that is, (S$^\Box$) for $T$. It is the stronger conclusion, and the one needed for Bacon's conjecture ([[structuralism]]) and for the inconsistency of Strong Possibility ([[strong-possibility-signature-r-inconsistent]]). It is also the easier route when $T^\Box$ is a theory already dealt with. Suppose $T=N+A$, where $N$ is closed under necessitation, and suppose that beneath any pointed model of $N$ one can put a new world at which $A$ holds, so that the result is again a model of $N$. Then $T^\Box=N$. For if $\nvdash_N P$, take a model of $N$ at whose distinguished world $P$ fails and put such a world beneath it: $A$ holds there and $\Box P$ does not, so $\nvdash_T\Box P$.

For the inconsistency of Strong Possibility an extension needs (S$^\Box$) and must also have [[descriptive-coalesced-sum|descriptive coalesced sums]]. The second is a separate condition, and it can fail when the first holds.
