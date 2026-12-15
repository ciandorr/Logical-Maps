# Finite Inextensibility without Actuality

At the designated root every inextensible relation is finite, and no true proposition entails every truth. So Finite Inextensibility does not imply Actuality, and neither do Finite Rigidity and Finite Weak Rigidity, which hold at the same root. Finite Weak Inextensibility fails there. The construction uses ZFC.

The model is [[reduced-power-retraction]] with loops added at its roots. Equivalently it is [[cantor-loops-with-reduced-returns-and-maximalist-exits]], a construction of OpenAI Codex (GPT-6), prompted by Daniel Kodsi, without that model's entrances into an old model, which play no part in what is shown here. The write-up of the reduced-power retraction describes the two kinds of stage and how they fit together. This one says what the loops change.

## The construction

Let $G$ be the Cantor group: the infinite sequences of zeros and ones, added coordinate by coordinate modulo two. A function on $G$ is *locally constant* when its value at $g$ depends on only finitely many coordinates of $g$. Such a function takes only finitely many values.

There are two kinds of stage, roots (kind $r$) and sites (kind $s$), with one individual $0$ at a root and two, $0$ and $1$, at a site. For a relational type $\tau$ write $A^r$ and $A^s$ for the tuples of arguments at the two kinds, and set
$$
 R_\tau=\operatorname{LC}\Big(G,\ \mathcal P(A^r)\times\big(\mathcal P(A^s)^{\mathbb N}/{=^*}\big)\Big),
 \qquad S_\tau=\mathcal P(A^s)\times R_\tau ,
$$
where $\operatorname{LC}$ is the set of locally constant functions and $=^*$ is agreement of whole extensions at all but finitely many indices.

- A **root entity** $x$ assigns to each $g\in G$, locally constantly, a pair $x(g)=(E_g,[U_g])$ of the sort that was a root entity of the plain retraction: a set $E_g$ of root tuples, and the germ of a sequence $U_{g,0},U_{g,1},\ldots$ of sets of site tuples. Its actual extension is $E_0$, from its value at the zero sequence. The function $g\mapsto E_g$ is its *loop table*.
- A **site entity** is a pair $(S,x)$ as before: an actual extension $S$, any set of site tuples, and a return coordinate $x\in R_\tau$.

The maps between them are these.

- **Loops.** Each $g\in G$ gives a loop at a root. It translates a root entity, $(gx)(g')=x(g'+g)$, acts on a tuple coordinate by coordinate, and fixes the individual. So the extension of $x$ at the loop $g$ is $E_g$: a tuple $\bar y$ satisfies $x$ at that loop when $g\bar y\in E_g$.
- **Entrances and returns.** These are as in the plain retraction, with the germ read at zero. For each root entity $x$ choose a sequence $U^x$ representing the germ of $x(0)$, and put $h_ix=(U^x_i,x)$ and $j(S,x)=x$, so that $jh_ix=x$. On individuals $h_i0=0$, and $j$ sends both individuals to $0$.

The stages are those of the plain retraction. A stage has a kind, an index set $I$ and an ultrafilter $D$ on $I$, and its domains are the ultrapowers $R_\tau^I/D$ or $S_\tau^I/D$. A root-kind stage has an entrance for each family of free ultrafilters on $\mathbb N$, one for each index, acting by the $h_i$ index by index, and a site-kind stage has a single return, acting by $j$. The one addition is that a root-kind stage has a loop for each element $[g_l]$ of $G^I/D$, which translates by $g_l$ at the index $l$. As before the stages form a tree, a return leads to a fresh root, an entrance followed by its return is the diagonal embedding, and every stage is an ultrapower of one of the two base domains.

## What the loops change

A root entity is locally constant, so for some $n$ it is fixed by every $g$ whose first $n$ coordinates are zero. So **a root entity has only finitely many translates** $gx$. The arguments below use this, and one more fact of the same kind: for a root tuple $a$, the table that omits exactly $ga$ at each $g$ is locally constant, so it is the loop table of a root relation.

The root propositions are now the pairs of a clopen subset of $G$, the loop table, and a locally constant function from $G$ to $\mathcal P(\mathbb N)/\mathrm{Fin}$. In the plain retraction the first factor was $\mathbf 2$, and $(1,[\varnothing])$ said "this is a root": it was an atom, true at the root, and it entailed every truth. Its counterpart here is the proposition $w$ with full loop table and bottom germs. It still says "this is a root", but it is no atom, because every nonempty clopen set has a smaller one inside it. Any finitely many propositions have the same truth values at all the loops close enough to zero as they have at the root itself, so no proposition picks the root out.

A site is as it was, with the new root entities as return coordinates. In particular it still has, over each root entity, a site entity for every set of site tuples.

## Why this is a model of C

The verification is that of the plain retraction with one more clause, for the loops. An abstract $\lambda\bar y\, .\,\phi(\bar y,\bar a)$ on root parameters $\bar a$ denotes the function sending $g$ to the pair of $\{\bar y:\phi_r(\bar y,g\bar a)\}$ and the germ of $i\mapsto\{\bar z:\phi_s(\bar z,h_i(g\bar a))\}$. This function is locally constant because $g\bar a$ takes only finitely many values. Its translate by $g$ is the denotation of the same abstract on $g\bar a$, so denotations commute with the loops. They commute with the returns and, up to finitely many indices, with the entrances, as in the plain retraction, since $h_i$ reads the value at zero. Two distinct root entities differ in some $E_g$, and then in extension at the loop $g$, or in some germ, and then in extension after the loop $g$ and an entrance by an ultrafilter containing the set of indices where they differ.

This is the verification in the section "Why this is a model of C" of the write-up of [[cantor-loops-with-reduced-returns-and-maximalist-exits]], with its clauses for the old sections left out. It has not been checked separately for this model.

## No actual-world proposition

One root proposition entails another just when it is below it in both coordinates at every $g$, because the conditional is computed loop by loop and index by index. A true proposition has a loop table containing the zero sequence. That table is a clopen set, so it contains another point as well, and a smaller clopen set that still contains zero is the loop table of a second truth, which the first does not entail. So no truth entails every truth, and Actuality fails. The same splitting shows that every possible proposition is entailed by a different possible proposition, which is Atomlessness.

## Every inextensible relation is finite

Let $F$ be a relation that is inextensible at the root, so that it is weakly inextensible at the root and at every later stage. Let $E$ be its actual extension, and let $U_i$ be the actual extension of $h_iF$, so that $[U_i]$ is the germ of $F$ at zero. Call $X$ a *tester* for a relation at a stage when everything the relation holds of there necessarily satisfies $X$. A weakly inextensible relation entails each of its testers.

**Step 1: $E\subseteq j[U_i]$ for all but finitely many $i$.** Suppose not. Take a free ultrafilter $U$ containing the set of exceptions, and for each exceptional $i$ choose $a_i\in E\setminus j[U_i]$. At the site entered by $U$, let $T$ be the relation that at index $i$ is $(A^s,T_i)$, where $T_i$ is the root relation whose loop table omits only $ga_i$ at each $g$ and whose germs are full. Then $T$ is a tester for $F$ there. A current instance of $F$ is given by tuples $z_i\in U_i$ at almost every index, and $jz_i\ne a_i$ because $a_i\notin j[U_i]$. At the site itself $T$ is full. After the return the instance is $jz_i$ at index $i$, and after loops it is $gjz_i$, which is not $ga_i$. At every later site the transport of $T$ is full, and each later return restores the loop translates. But $F$ does not entail $T$: after the return $F$ is the constant sequence of $F$, and the tuple given by the $a_i$ satisfies it and not $T$. So $F$ is not weakly inextensible at that site, a contradiction.

**Step 2: $E$ is finite.** Suppose not. For the cofinitely many $i$ of step 1 choose distinct $x_i\in E$, and $b_i\in U_i$ with $jb_i=x_i$. Let $X$ be the root relation with full loop table whose germ at every $g$ is that of the sequence whose $i$th set omits only $b_i$. The loops fix $X$. Then every root tuple $x$ necessarily satisfies $X$. At a later root, $x$ is a loop translate $gx$ at each index, and $X$ is full. At a site whose last entrance index is $i$, $x$ is $h_i(gx)$ and $X$ omits only $b_i$; and $h_i(gx)=b_i$ requires $gx=jb_i=x_i$. Since $x$ has only finitely many translates, that holds for only finitely many $i$, and a free ultrafilter ignores finitely many indices. So $X$ is a tester for $F$ at the root. But at the first entrance the tuple given by the $b_i$ satisfies $F$ and not $X$. So $F$ is not weakly inextensible at the root, a contradiction.

A relation whose actual extension has $n$ members is counted by the $n$th numeral, so $F$ is finite. Step 2 is the argument of the section "Inextensible comprehension" in the plain retraction's write-up. Step 1 replaces that section's tester, whose return coordinate had actual extension $j[S]$, by one whose return coordinate has a loop table.

## Why the weak principle fails all the same

The property $\lambda p\, .\,w$ of propositions, with $w$ the proposition "this is a root" above, is coextensive with $\lambda p\, .\,\top$ at the root, so it is not finite. It is weakly inextensible at the root. A tester for it necessarily holds of every root proposition. At each loop $g$ its extension therefore contains $gp$ for every root proposition $p$, and $g$ permutes the root propositions, so its loop table is full. An arrow from the root to a later root is composed of loops and of entrances followed by returns, so it sends the tester to the family of its loop translates, whose extension is the later root's whole domain. At a site $\lambda p\, .\,w$ is empty. So it entails the tester.

It is not inextensible, and here the two principles come apart. At a site $\lambda p\, .\,w$ is empty, so $\lambda p\, .\,\bot$ is a tester for it there, but after the return it has instances again. This is step 1 at work: the germ of $\lambda p\, .\,w$ is empty, so its actual extension is not covered by the $j[U_i]$. In general a relation with infinite actual extension either has entrance extensions that cover it, and then fails weak inextensibility at the root by step 2, or has not, and then fails it at a site. The returns are essential to the second case. In [[symmetric-cohen-classes-with-new-numbers]], where nothing returns from the ultrapower, the corresponding relation is inextensible.

## The other verdicts

Every set of tuples is the actual extension of a root entity with constant loop table. So what depends only on actual extensions is as in a full model: Transversal Choice holds, every number at $t$ is a standard numeral, and the Axiom of Infinity holds at $t$. The model's own argument in the record gives a countable family of propositions with no least upper bound.

Weakly Rigid Power holds, and Weakly Inextensible Comprehension and the Barcan Formula at $t$ fail, by the section "Finite weakly rigid bounds" of the write-up of [[cantor-loops-with-reduced-returns-and-maximalist-exits]], whose testers are full on the old sections and so apply here unchanged. Necessary Finite Rigidity fails: at a site, the site entities over one root entity are the extension of a rigid relation.

Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 10 December 2026, in answer to Cian Dorr's questions whether Finite Inextensibility implies Actuality and whether the Maximalist part of Codex's model does any work. The proofs in the sections on Actuality, on inextensible relations and on the weak principle are new here and have not been independently checked.

## ND, strong atoms, 5-necessity and the modal frame

Added by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.

**ND holds.** Every arrow out of the root is injective at every type. A loop translates a locally
constant table by a group element, a bijection. An entrance followed by its return sends a root
entity to its constant sequence, and the loops of a later root, chosen at each index, translate
index by index. So any arrow $f$ from the root, followed by a return if it ends at a site, sends
$x$ to the class of a sequence of translates $g_lx$; and $x\ne y$ gives $g_lx\ne g_ly$ at every
index. A map that becomes injective after composition is injective. The map then derives the
rest: 5 and B hold at the root, hence Irrecoverability. Directly: a true root proposition $q$ is
possible at every world the root sees, since from a site the return restores a translate of $q$
and a loop takes it back to $q$.

**Grz fails.** The proposition $w$ of "No actual-world proposition" is true at the root and false
at every site. Every truth $q$ at the root is possible everywhere the root sees, so
$\Box(\Diamond q\to w)$ fails and $w$ is not ND-necessary. So Truths are ND-necessary fails, and
with it Everything Entails Its ND-Necessity and Grz.

**□Irrecoverability fails**, at every site, by the group's shared argument (see the write-up of
[[reduced-power-retraction]], section "□Irrecoverability fails at sites").

**Necessarily every atom is strong.** At every relational type the root entities have no atoms: a
nonzero entity is nonzero in one coordinate throughout a clopen set on which its table is constant,
and making it bottom off one half of a splitting of that set gives a smaller nonzero entity. At a
site, $(S,x)\le(S',x')$ iff $S\subseteq S'$ and $x\le x'$ at the root after the return, so the
atoms are the $(\{\bar a\},\bot)$. Such an atom decides every entity at the site and goes to
$\bot$ at the return. Later stages are ultrapowers of the base kinds, so by Łoś their atoms are
families of base atoms.

**Truths are not 5-necessary.** Let $X$ at type $tt$ have, at every loop, actual extension the root
propositions with full loop table and germ the constant sequence of the site propositions with
actual value $1$. At a root stage $X$ tests truth at all loops; at a site it is the identity. The
loops of a root stage form a group, so testing at all of them is an S5 box, and the identity is N,
K and B; so $X$ is an S5 operator, and $\Box_5\le X$. A truth whose loop table is a proper clopen set
containing zero, with bottom germs, fails $X$. This is the argument of OpenAI Codex (GPT-6),
prompted by Daniel Kodsi, for [[cantor-loops-with-reduced-returns-and-maximalist-exits]], with the
old model left out.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §§3.4–3.5, pp. 55–61, typed intensional action models
