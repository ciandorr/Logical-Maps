# Transversal and Analytic Necessitism imply Arithmetic Necessitism

**Theorem.** Assume Transversal and Analytic Necessitism. Then at every type
$\sigma$, $\Box I^*_\sigma$ implies that the Frege numbers $N=\mathbb N_\sigma$
are rigid: Arithmetic Necessitism holds at $\sigma$.

The proof has two steps. Transversal yields a real number structure at the
type $\tau=\nu t$, where $\nu=(\sigma t)t$. Analytic Necessitism then yields a
rigid one, and the natural-number part of
[the map's isomorphism proof for real number structures](https://github.com/zwlgzwlg/Logical-Maps/blob/4bb9287187ed7cb09567eb3a6302cb896c986ec4/logical-maps/topics/classicism/background/arithmetic.md#L447)
matches its numbers with $N$ necessarily, so that its rigidity carries over
to $N$.

## A real number structure from a transversal

Fix $\sigma$, assume $\Box I^*_\sigma$, and write $0,S$ for Frege zero and
successor. Let $T$ be a transversal for properties of $\nu$: it holds of
exactly one property from each class of coextensive properties of $\nu$.
We build a real number structure at $\tau$.

*Numbers.* For $n\in N$ put $h_n=\lambda m.\,m=n$. Distinct numbers have
distinct haecceities, as applying them to $n$ shows. Take as numbers the
$h_n$ for $n\in N$, with zero $h_0$ and successor $h_n\mapsto h_{Sn}$; the
number property and successor relation are defined by quantifying over $N$.
Since $I^*_\sigma$ holds, the Peano axioms carry over along $n\mapsto h_n$.
For leastness, if $Y$ holds of $h_0$ and is closed under this successor, then
$\lambda n.\,Y(h_n)$ is inductive for $N$.

*Reals.* Take as reals the $x$ with $Tx$ and $\forall n.\,xn\to Nn$, and let
$h_n$ be a member of a real $x$ just when $n\in N$ and $xn$. Two reals with
the same members agree on $N$ and hold of nothing else, so they are
coextensive, and $T$ makes them identical. For fullness, given a property $Y$
of type $\tau t$, the representative under $T$ of
$\lambda n.\,Nn\land Y(h_n)$ is a real whose members are just the $h_n$
with $Y(h_n)$. (The definition allows a number to be a real.)

So Transversal for properties of $\nu$ gives a real number structure at
$\tau$, and hence makes one possible. The lemma below completes the proof.

## Matching the numbers with a rigid structure {#matching-numbers}

**Lemma.** Suppose Analytic Necessitism holds at a type $\tau$ and there could
be a real number structure at $\tau$. Then Arithmetic Necessitism and the
Necessity of Arithmetic hold at every type $\sigma$.

**Proof.** Analytic Necessitism gives a rigid structure $\mathfrak B$ at
$\tau$ that is necessarily a real number structure. Write $D,o,A$ for its
number property, zero and successor relation. So $D$ and $A$ are rigid,
distinct $\mathfrak B$-numbers are necessarily distinct, and necessarily
$(D,o,A)$ is a Peano system. Fix a type $\sigma$ with $\Box I^*_\sigma$ and
put $\nu=(\sigma t)t$; $\tau$ and $\nu$ may differ.

Let $J(a,n)$, for $a$ of type $\tau$ and $n$ of type $\nu$, say that $Da$,
$Nn$, and $(a,n)$ belongs to every relation that contains $(o,0)$ and
contains $(a',Sn')$ whenever it contains $(a'',n')$ and $Aa''a'$. This is one
relation, defined from the fixed $D$, $o$ and $A$. Whenever $I^*_\sigma$
holds, both systems are Peano, and $J$ is a bijection between $D$ and $N$
that sends $o$ to $0$ and successors to successors: this is the first half of
the isomorphism proof cited above, which uses only the two Peano systems. So,
given $\Box I^*_\sigma$, necessarily $J$ is such a bijection.

**Matched pairs are necessarily matched.** We show
$$
 \forall n\in N.\,\forall a.\,J(a,n)\to\Box J(a,n)
$$
by induction on $N$, which applies to this modal predicate like any other.
For $0$: its match is $o$, and $J(o,0)$ is necessary. For $Sn$: let $a$ be its
match and $a_0$ the match of $n$. Then $Aa_0a$, since $J$ preserves successor
and $Sn$ has only one match. By the induction hypothesis $\Box J(a_0,n)$, and
$\Box Aa_0a$ since $A$ is persistent; so the closure condition gives
$\Box J(a,Sn)$. The premises of this argument are all necessary, so its
conclusion holds necessarily too.

**Weak inextensibility transfers.** Suppose every $n\in N$ necessarily
satisfies $X$. Let $a\in D$ and let $n$ be its match. Then $\Box J(a,n)$ and
$\Box Xn$, and $J$ is necessarily single-valued, so
$$
 \Box\forall m.\,J(a,m)\to Xm.
$$
Weak inextensibility of $D$, applied to $\lambda a.\,\forall m.\,J(a,m)\to Xm$,
gives $\Box\forall a.\,Da\to\forall m.\,J(a,m)\to Xm$. Necessarily every
member of $N$ is matched with a member of $D$, so $\Box\forall m.\,Nm\to Xm$.
Thus $N$ is weakly inextensible. The premises are again necessary, so
necessarily $N$ is weakly inextensible; that is, $N$ is inextensible. It is
persistent by [the Frege-number persistence lemma](pure-possibility-implies-axiom-of-infinity-t.html),
so it is rigid. This is Arithmetic Necessitism at $\sigma$.

The matching also shows directly that distinct numbers are necessarily
distinct, the extra conjunct in Barton and Goodsell's form, though in C
$\Box I^*_\sigma$ already gives this by Goodsell's Lemma 4. Distinct
$m,n\in N$ have distinct matches $a,b$. Necessarily $a\ne b$, since
$\mathfrak B$ is rigid, and necessarily $J(a,m)$ and $J(b,n)$. Since $J$ is
necessarily injective, necessarily $m\ne n$.

For the Necessity of Arithmetic, let $P$ be an arithmetical sentence at
$\sigma$, and assume only the guard $I_\sigma$ where it holds, not
$\Box I^*_\sigma$. Wherever $I_\sigma$ holds, so does $I^*_\sigma$
([equivalent forms of Potential Infinity](../index.html#background/arithmetic)),
and the Peano isomorphism $J$ makes $P$ equivalent to its reading in the
numbers of $\mathfrak B$. Analytic Necessitism implies
[the Necessity of Analysis](analytic-necessitism-implies-necessity-of-analysis.html),
and $\mathfrak B$ is necessarily a real number structure, so that reading is
necessarily true or necessarily false. Hence
$\Box(I_\sigma\to P)\lor\Box(I_\sigma\to\neg P)$.
[Application to models with disagreeing arithmetic](analysis-with-disagreeing-arithmetic.html)

## Possible Transversal suffices

Transversal is used only to build a real number structure at some accessible point, and Analytic
Necessitism asks only that one be possible. So the theorem holds with the weaker premise that
Transversal is *possible*, and indeed only its instance for properties of $\nu$.

## Paper references

- **Formulation: Continuum Contingency.** Barton, Neil, and Zachary Goodsell. Continuum Contingency. Draft dated 14 October 2026, 47 pages. Stitches a ground model of set theory to the canonical model of a forcing extension to show that Classicism with □Rigid Comprehension, □Relational Choice and an axiom of infinity is consistent with first- and second-order continuum contingency, together with □Atomicity at type t (Theorem 21) or with Recombination (Theorem 22, which refutes Atomicity at type t, Corollary 23); formalizes the coin-toss argument (Theorem 9). Read directly on 19 October 2026; locators refer to this draft. — §5.8, eqs. (29)–(32)
