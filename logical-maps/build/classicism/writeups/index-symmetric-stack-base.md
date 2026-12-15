# Reduced-power stack over an index-symmetric base

A model of C in which Finite Inextensibility, and hence Finite Rigidity, is necessary, while Finite
Weak Rigidity fails: at the evaluation point Weak Rigid Comprehension and Boolean Completeness hold
and there are infinitely many propositions. Construction and proofs by Claude Opus 5.5 (Anthropic),
prompted by Cian Dorr, 12 December 2026, in answer to his question whether necessary Finite Rigidity
implies Finite Weak Rigidity. It modifies the [[reduced-power-stack]] of Claude Fable 5.2
(Anthropic), prompted by Cian Dorr, 11 December 2026, whose notation and lemmas are used throughout.
Nothing here has an independent checker or a Lean verification.

## The idea

In the stack, an infinite weakly persistent relation $F$ fails weak inextensibility because a
tester can omit, at the entrance $n$, the image of the $k(n)$th member of $F$, for a slowly growing
$k$: each member is omitted at finitely many entrances only, so it necessarily satisfies the tester,
while $F$ does not entail it. The tester treats different indices differently. Here the evaluation
point has only testers that treat all indices alike, so it cannot run this diagonal argument, and an
infinite relation can be weakly rigid there. Every entrance from it leads to a stage with all the
stack's testers, so no infinite relation is weakly rigid at those, and since weak rigidity at the
evaluation point concerns the evaluation point only while rigidity is necessary weak rigidity,
Finite Rigidity survives at the evaluation point.

## The symmetric entities

Let $\Pi$ be the group of finitary permutations of $\mathbb N$, acting on $\mathbb N^+$ coordinatewise.
It acts on the stack's entities by recursion on the type: on the individual trivially, and on an
entity $x$ of relational type by acting on the members of its extensions and forecast values and
reindexing its forecasts,

$$
(\pi x)_m:=\bigl(\pi[E^x_m],\;[s\mapsto\pi[G^x_m(\pi^{-1}s)]]\bigr).
$$

From the definitions, $\pi j=j\pi$, $\pi h_n=h_{\pi n}\pi$, and $\pi(F\cdot x)=(\pi F)\cdot(\pi x)$.

Call a function $G$ on $\mathbb N^+$ with values sets of tuples *equivariant* if
$G(\pi s)=\pi[G(s)]$ for all $\pi$ and $s$, and call an entity *symmetric* if every layer has an
equivariant representative of its forecast and every member of its extensions is symmetric (for
forecast values, see below). A symmetric entity is fixed by every $\pi$.

Call $s$ *injective* if it has no repeated term. The injective sequences, with the empty one, form a
broad tree, and they make up, for each length, a single orbit of $\Pi$.

**Lemma 1.** If $S\subseteq\mathbb N^+$ is preserved by $\Pi$ and contains the nonempty members of a
broad tree $T$, then $S$ contains every injective sequence.

*Proof.* Given an injective $s$ of length $L$, choose $t_1,\ldots,t_L$ one after another, each in the
cofinite set of continuations allowed by $T$ and distinct from the earlier ones. Then
$t\in T$ is injective, and some finitary $\pi$ maps $s_i$ to $t_i$; so $s=\pi^{-1}t\in S$. $\square$

So two equivariant representatives of one forecast agree at every injective sequence, and a
symmetric entity has a canonical representative, equivariant and empty off the injective sequences.

## Stages and domains

A stage reached from the evaluation point is described, as in the stack, by a word $h_sj^m$; its
*depth* is the number of entrances in $s$ that have not been undone by returns, which in the normal
form $h_sj^m$ is $|s|$. The base stages are the stages of depth 0 (the evaluation point and the
stages reached by returns from it). The domains are defined together, by recursion on the type:

- $B_\tau$, the domain of a base stage, consists of the symmetric entities whose layer-$m$
  extension is a set of tuples from the $B$-domains and whose layer-$m$ forecast at $s$ is a set of
  tuples from the $D_{|s|}$-domains;
- $D_d$, for $d\ge1$, consists of the entities $y$ whose top $d$ layers are arbitrary, subject to the
  same constraint on where their tuples come from (layer $k<d$ speaks of depth $d-k$, its forecast at
  $s$ of depth $d-k+|s|$), and with $j^dy\in B$.

$j$ maps $D_d$ to $D_{d-1}$ ($D_0:=B$) and $B$ to $B$; $h_n$ maps $D_d$ to $D_{d+1}$. Every permutation
maps each domain onto itself and commutes with $j$, $h_n$ and application; and application maps
$D_d\times D_d$ into $D_d$, because the bottom part of $F\cdot x$ is $j^dF\cdot j^dx$, an application
of symmetric entities.

The interpretation is that of the stack write-up, with each quantifier at a stage of depth $d$ ranging
over $D_d$, so that the layer-$m$ extension of $[\![\lambda x\, .\,M]\!]^g$ quantifies over the domain
of depth $d-m$ (base if $m\ge d$) and its forecast at $s$ over depth $d-m+|s|$, and with each logical
constant given at each stage by the same recipe on that stage's domain. The transport identities
(2) of the stack, the truth conditions, substitution, β, η and Logical Equivalence go through as
there. The one thing to add is that denotations lie in the domains: by induction on terms,
$[\![M]\!]^{\pi g}=\pi[\![M]\!]^g$, since $\pi$ is an automorphism of the whole structure; so a term
whose parameters are symmetric denotes a symmetric entity, and the representative computed from
equivariant representatives of the parameters is itself equivariant. The bottom part of a
denotation at depth $d$ is the denotation under $j^dg$, which has symmetric values. Every set
$S\subseteq B_\sigma$ is the layer-0 extension of a member of $B$ (all other entries empty), since
its members are fixed by $\Pi$; so identity is also Leibniz identity at base stages. At stages of
positive depth the same holds, the top layer being arbitrary.

**Necessity** is as in the stack: $\Box\varphi$ holds iff $\varphi$ holds after any number of returns
followed by almost any sequence of entrances. At a base stage, by Lemma 1, a condition on a
symmetric tuple that holds for almost all sequences holds at every injective sequence, so
$X\le Y$ for symmetric $X,Y$ iff, layer by layer, $E^X_m\subseteq E^Y_m$ and $G^X_m(s)\subseteq G^Y_m(s)$ at
every injective $s$ (canonical representatives).

## Weak Rigid Comprehension at base stages

Let $S$ be a set of tuples from $B$, and let $W$ have layer $m$

$$
\bigl(j^m[S],\;[s\mapsto h_s[j^m[S]]]\bigr),
$$

with the canonical representatives, so $W$ is symmetric. For $\bar e\in S$, $W\cdot\bar e=\top$, so $W$ is
weakly persistent. Suppose $Z\in B$ and every $\bar e\in S$ necessarily satisfies $Z$. Then for each
$m$, $j^m\bar e\in E^Z_m$, and the set of $s$ with $h_sj^m\bar e\in G^Z_m(s)$ is preserved by $\Pi$
(because $Z$ and $\bar e$ are symmetric) and contains a broad tree, so by Lemma 1 it contains every
injective $s$. So, at every injective $s$, $h_s[j^m[S]]\subseteq G^Z_m(s)$, and $W\le Z$. Hence $W$ is
weakly rigid, and it is coextensive with every relation whose actual extension is $S$.

Taking for $S$ the set $\{p_k:k\in\mathbb N\}$, where $p_k$ has truth value 1 in layer $k$ and 0
elsewhere and forecasts constantly 0 (symmetric), gives an infinite weakly rigid property of
propositions: by the stack's lemma on finiteness, which holds at base stages because the numerals
are closed terms and every set of propositions is an extension, it is not finite. So Finite Weak
Rigidity fails at the evaluation point. (It also follows from Weak Rigid Comprehension and the Axiom
of Infinity at $t$, by the recorded results.)

## Finite Inextensibility at every stage

*Stages of positive depth.* Let $d\ge1$. The stack's arguments that an inextensible, or weakly
rigid, relation has a finite actual extension use testers that are full except in the top layer
(case 2 and the weak-rigidity argument) or in the layer under the top of an entity one entrance
further on (case 1). At depth $d$ these testers have arbitrary top layers, at depth $d+1\ge2$ the
layer under the top is also arbitrary, and the full remainder is the symmetric entity $\top$. So they
lie in the domains, and every inextensible and every weakly rigid relation at a stage of positive
depth is finite.

*Base stages.* Let $F\in B$ be inextensible, with layer-0 extension $E$ and forecast $G$. For almost
all $n$, $h_nF$ is inextensible at a stage of depth 1, so $G(n)$ is finite by the previous paragraph.
If $\bar a\in E\setminus j[G(n)]$, the tester $T\in D_1$ that is full except that layer 1 has extension
$A\setminus\{\bar a\}$ is admissible: layer 1 belongs to the bottom part, which is the symmetric
entity with that extension in layer 0 ($\bar a$ is fixed by $\Pi$). As in case 1 of the stack, every
member of $h_nF$ necessarily satisfies $T$, while $jh_nF=F$ holds of $\bar a$ and $jT$ does not; so
$h_nF$ is not weakly inextensible. Hence $E\subseteq j[G(n)]$ for almost all $n$, and $E$ is finite.

Thus Finite Inextensibility holds at every stage, and so is necessary at the evaluation point; so is
Finite Rigidity. (Directly for Finite Rigidity: a weakly persistent $F\in B$ has $h_n[E]\subseteq G(n)$
for *every* $n$, by Lemma 1, $h_n$ is injective, and the image $h_nF$ must be weakly rigid at depth 1.)

## Propositions and completeness

At a base stage, by the description of $\le$, the order on $B_\tau$ is the product, over layers, of
inclusion of extensions and inclusion of forecast values at injective sequences. The pointwise union
of any set of members of $B_\tau$ is in $B_\tau$ (unions of equivariant functions are equivariant) and
is their least upper bound. So Boolean Completeness holds at the evaluation point, at every
relational type. At type $t$, $\Pi$ acts trivially on truth values, so a symmetric forecast is
constant on the injective sequences of each length: the propositions are the power-set algebra of
$\mathbb N\times(\{\ast\}\cup\mathbb N^+)$, one coordinate for the truth value of each layer and one for
each length of its forecast. It is atomic.

At a stage of depth one the propositions include all forecasts in their top layer, and the stack's
argument against Countable Boolean Completeness at $t$ applies there. So Countable Boolean
Completeness is not necessary.

## Other facts

There is one individual at every stage, so the Infinity Schema fails at $e$, and Potential Infinity
fails at $e$: that there are two individuals is false at every stage. There are infinitely many
propositions at every stage (the $p_k$ at base stages, the stack's at the others), so the Axiom of
Infinity at $t$ is necessary.

The choices used are those of the stack's finiteness arguments (a sequence of distinct members of
an infinite extension); everything else is explicit.

## Choice

Transversal Choice holds at the evaluation point: it concerns actual extensions only, and every set
of tuples from $B$ is the layer-0 extension of a member of $B$, so a transversal chosen in the
metatheory is the extension of a relation of the model. Relational Choice follows by the recorded
implication.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C; §§3.4–3.5, pp. 55–61, action models
