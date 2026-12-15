# Recursion along modal predecessor relations in C

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This is a partial result about the unboxed RC and TC question. The proof below is internal to C through §4. The attached source file `FutureRec.lean` uses the Logical Maps shallow formalization. It has passed both the Classicism and relational type checks, using Lean 4.33.1. It does not assume that the modal order of labels is an order of individuals.

## 1. Induction with a box over the predecessors

Write $r(b,a)$ for a relation of any admitted label type $\iota$. For $P$ of type $\iota t$, put
$$
  [r]P(a) := \Box\forall b\,(r(b,a)\to P(b)),\qquad
  \mathrm{Prog}_r(P):=\Box\forall a\,([r]P(a)\to P(a)).
$$
Define
$$
  I(r):=\forall P\,(\mathrm{Prog}_r(P)\to\forall a\,P(a)).
$$
This is stronger in the relevant respect than the ordinary test of well-foundedness. For instance, to establish $[r]P(a)$ one must consider predecessors of the transported $a$ which first appear at later worlds. We will only assume this induction principle where specified.

A history $H$ has type $\iota\sigma t$. An operator $F$ on histories is *local* for $r$ if
$$
  \forall H,I,a\quad \Box\forall b\,(r(b,a)\to H_b=I_b)
                         \ \longrightarrow\ F(H)_a=F(I)_a.
$$
Here $H_b$ is the property entity $H(b)$.

**Recursion theorem.** If $\Box I(r)$ and $F$ is necessarily local, some $G$ satisfies $G_a=F(G)_a$ for all $a$. In fact $G$ is given by one term, so the equations also hold necessarily by applying the theorem and axiom 4. No choice is used here. No transitivity, linearity, or stability of $r$ under transport is required.

### Proof

Say that $H$ is correct on $X$ if
$$
 \Box\forall a\; \big[\Box X(a)\to
   ( H_a=F(H)_a \ \land\ [r](\lambda b.\Box X(b))(a) )\big].
$$
Say $H$ covers $a$ if for some such $X$ we have $\Box X(a)$. This assertion persists. If $H$ covers $a$ then $H_a=F(H)_a$ and necessarily $H$ covers each predecessor of $a$. For this latter claim transport the same witness $X$ and use 4.

Two histories covering $a$ agree at $a$. Indeed, this assertion about all pairs of histories is progressive. If it holds necessarily of every predecessor, histories covering $a$ agree necessarily at each predecessor, so locality and their two equations give agreement at $a$. Apply $I(r)$. The proof works at every accessible point under the boxed assumptions.

Set $S(a):=\exists H\, (H\text{ covers }a)$, and put
$$
 G_a(x):=\exists H\;(H\text{ covers }a\land H_a(x)).
$$
If $H$ covers $a$, then necessarily $G_a$ and $H_a$ agree in extension, since coverage persists and the uniqueness conclusion applies everywhere. By Intensionality, $G_a=H_a$. The same holds necessarily for the predecessors. Locality now implies $G_a=F(G)_a$ wherever $S(a)$ holds. This conclusion holds at every accessible point.

It remains to prove $S$ progressive. Assume $[r]S(a)$. Set $X(b):=S(b)\lor b=a$ and $H:=F(G)$. At any later point and for any $b$ with $\Box X(b)$, either $S(b)$ or $b=a$, so in either case $[r]S(b)$. As $S$ persists, each relevant predecessor necessarily belongs to $X$ in the sense required for correctness. Also on every such predecessor $G$ and $F(G)$ agree as entities. Thus
$$
 H_b=F(G)_b=F(F(G))_b=F(H)_b.
$$
This proves correctness on $X$. Since $\Box X(a)$, we get $S(a)$. Apply $I(r)$ once more. This is the theorem `recursive`. $\square$

## 2. Dependent choice for these relations

Let $H|_{r,a}$ denote the exact term $\lambda b x.\,r(b,a)\land H_b(x)$. If $H_b=I_b$ necessarily for every predecessor then $H|_{r,a}=I|_{r,a}$ by Intensionality. Let $U(a,J,x)$ be an arbitrary admitted request for a next value with past history $J$. Assume $\forall a,J\,\exists x\,U(a,J,x)$ at the present point.

Apply RC only to membership on properties of $\sigma$, allowing every value for an empty property. This gives $K$ which, for each instantiated $B$, selects a unique $x$ with $B(x)$. Define
$$
 B_{a,H}:=\lambda x.\,U(a,H|_{r,a},x), \quad
 F(H)_a(x):= B_{a,H}(x)\land K(B_{a,H},x).
$$
This $F$ is necessarily local, whether $K$ is a selector or not. With $\Box I(r)$ the recursion theorem gives $G$. At the present point $G$ is single-valued and total and
$$
  G_a(x)\to U(a,G|_{r,a},x).
$$
This is `dependentChoice`. Its conclusion involves the actual specified history term. No claim of invariance of $U$ under current coextension of histories is needed.

## 3. A size restriction on every failed instance of TC

Define
$$
 A_r(a):=\Box\forall P\,(\mathrm{Prog}_r(P)\to P(a)).
$$
Call $a$ accessible for $r$ if $A_r(a)$. This is persistent and progressive. For progressivity, if $[r]A_r(a)$ and $P$ is progressive then at every later point every predecessor satisfies $P$, and the same reasoning works at all further points. Hence $P(a)$ follows wherever it must. In particular $I(r)$ suffices to give $A_r(a)$ for all current labels.

The restricted relation $r'(b,a):=r(b,a)\land A_r(b)$ satisfies $\Box I(r')$ unconditionally. Indeed every $r'$-progressive $P$ is $r$-progressive, so it holds at all accessible labels, at every later world as well. This gives $[r']P(a)$ for every $a$, proving the claim. This change of relation may change the intension of a history in §2. We use it below only to preserve current edges between accessible labels.

**Theorem.** Assume just RC from $\sigma t$ to $\sigma$. Suppose an equivalence relation $E$ on $\sigma$ has no transversal. Let $B$ be any partial transversal. Let $D$ be any represented set of labels of any type, such that

* every $a\in D$ is accessible for $r$;
* for distinct $a,b\in D$ at least one of $r(a,b)$ and $r(b,a)$ holds.

For each $a\in D$ let $C_a$ meet every $E$-class, given as one admitted relation. Then a single represented graph assigns to every $a\in D$ a unique $x_a\in C_a$, in pairwise distinct classes, all missed by $B$. Some class is still missed even after all these choices have been made.

**Proof.** Use $r'$ and the recursion operator of §2 without assuming seriality of its request. Request $x$ such that

* $C_a(x)$;
* $x$ is unrelated to every member of $B$;
* $x$ is unrelated to every value already in the supplied history on a label in $D$.

The recursion theorem still gives $G$. Every output meets the request even if some rows are empty. A nonempty row is single-valued by the selector property. Two outputs on distinct labels in $D$ are unrelated since at least one of the labels occurs as a predecessor of the other under $r'$. Thus $B$ together with all the outputs on $D$ is an admitted partial transversal. By hypothesis this misses a class. Every $C_a$ for $a\in D$ meets that missed class, so the actual request at every such label is instantiated. The selector therefore makes every required row nonempty. $\square$

The proof, including the argument about possible empty rows, is `classesForAccessible`.

## 4. A usable test on the labels

Suppose $r$ is a well-order on $D$ at the present point with no extra predecessors of members of $D$. Assume that for each $a\in D$ the specific property $r(-,a)$ is weakly inextensible. This means
$$
 (\forall b\,(r(b,a)\to\Box P(b)))\to [r]P(a)
$$
for each $P$. Ordinary induction at the present point gives $A_r$ throughout $D$. At a step, accessibility of the predecessors gives their necessary accessibility by 4. Weak inextensibility then gives $[r]A_r(a)$, so use progressivity. This is `segmentCriterion` and `classesBySegments`.

No weak inextensibility of the entire label domain is assumed. For example, the proper initial segments of the internal Frege numbers are internally finite. To apply this criterion one needs weak inextensibility of the actual predecessor predicates as intensions. A coextensive finite disjunction by itself would not establish this. One can instead use the successor presentation of the number order with its necessary recursion equations under an infinity guard, or use explicit finite numerals externally.

## 5. Why this has not proved TC

The conclusion constructs many distinct representatives simultaneously. It does not say that any chain of available labels can enumerate all classes. The key obstruction is to produce a comparable accessible family large enough for a diagonal argument. In particular the collection of all well-order presentations ordered by current order type is a preorder with tied codes. Selecting one code per tie would already be a transversal problem. It is also unjustified to transfer a comparison of ordinal positions to all transported codes.
