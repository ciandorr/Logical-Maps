# Maximalism (pure) and Irrecoverability are incompatible

Proof by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026. The idea, to
apply Irrecoverability to a pure sentence that says of a test sentence that it is a
counterexample to Irrecoverability, and to let Maximalism turn the consistency of such
sentences into their possibility, was suggested by Cian Dorr.

**Claim.** C + Maximalism (pure) + Irrecoverability is inconsistent. Of Maximalism the proof uses
only that two particular closed pure sentences, each consistent with C, are possible.

Notation is that of Background: $\Box p:=(p=\top)$, $\Diamond p:=\neg\Box\neg p$. The modal logic
used is T and 4, both theorems of C, together with necessitation of theorems of C. "World" talk
below is shorthand for the usual S4 reasoning with these principles; every step is a step in C.

## 1. The counterexample matrix

For a proposition $p$ put

$$
\mathrm{Irr}(p):=\forall q\,.\,q\to\Box\bigl(\neg p\to\Box(p\to\Diamond q)\bigr),\qquad
G(p):=p\land\mathrm{Irr}(p).
$$

Irrecoverability is $\forall p\,.\,p\to\Diamond G(p)$. Unfolding, $\neg G(p)$ together with $p$ says

$$
\exists q\,.\,q\land\Diamond\bigl(\neg p\land\Diamond(p\land\neg\Diamond q)\bigr):
$$

some truth $q$ is lost for good at a world reached by losing $p$ and regaining it.

## 2. The sentences

- $s$: there is no fixed-point-free involution of the individuals,
  $\neg\exists R^{eet}\,.\,\forall x\,(\neg Rxx\land\exists y\,(Rxy\land\forall z\,(Rxz\to z=y)))\land\forall x\forall y\,(Rxy\to Ryx)$.
  With finitely many individuals and every relation available, $s$ says that their number is odd.
- $Y$: there are infinitely many individuals, the Axiom of Infinity at type $e$.
- $K:=\neg G(s)\land\neg Y$ and $t:=s\land\Box K$.
- $P:=t\lor(\Diamond t\land\Diamond Y)$.

All four are closed and pure.

## 3. C proves $\Box(P\to\neg G(P))$

Since the argument below is a proof in C from no premises, necessitation gives its boxed form; it
suffices to show $P\to\neg G(P)$. Two facts are used throughout:

(a) $t\to\Box t$ fails in general, but whatever is accessible from a world with $\Box K$ again has
$\Box K$ (by 4), so a world after a $t$-world has $t$ exactly when it has $s$;

(b) a world with $\Box K$ has $\Box\neg Y$, hence $\neg\Diamond Y$, and also $\Box\Box\neg Y$, hence
$\neg\Diamond\Diamond Y$.

**Case 1: $t$.** Then $K$ holds (T), so $\neg G(s)$; with $s$ this gives $q$ true here, a later world
$v$ with $\neg s$, and a world $u$ after $v$ with $s\land\neg\Diamond q$. At $v$: $\neg s$ gives $\neg t$,
and by (b), since $v$ is after a world with $\Box K$, $\neg\Diamond Y$, so $\neg(\Diamond t\land\Diamond Y)$;
hence $\neg P$. At $u$: $s$ and, by (a), $\Box K$, so $t$, hence $P$; and $\neg\Diamond q$. So $q$, which
is true here, witnesses $\neg\mathrm{Irr}(P)$, and $\neg G(P)$.

**Case 2: $\neg t$, so $\Diamond t\land\Diamond Y$.** Take $q:=\Diamond Y$, true here. By $\Diamond t$
there is a later world $z$ with $t$; as in Case 1, $z$ sees a world $v$ with $\neg s$, and $v$ a world $u$
with $s$. As in Case 1, $v$ has $\neg P$ and $u$ has $t$, hence $P$. And $u$, after a world with $\Box K$,
has $\neg\Diamond\Diamond Y$ by (b), that is $\neg\Diamond q$. So again $\neg\mathrm{Irr}(P)$ and
$\neg G(P)$.

## 4. Consistency witnesses

**$t$ is consistent with C.** It holds at the evaluation point of
[full-omega-chain-new-individuals](full-omega-chain-new-individuals.html): objects $W_k$ ($k\in\mathbb N$),
one arrow $f_{jk}$ when $j\le k$, and $k+1$ individuals at $W_k$, included along the arrows; the model is
full. A closed sentence holds at an arrow $f_{jk}$ just when it holds at the identity of $W_k$.

- $s$ holds at $W_k$ exactly when $k$ is even: by fullness the relations at $W_k$ include every binary
  relation on its $k+1$ individuals, and a fixed-point-free involution exists just when $k+1$ is even.
  In particular $s$ holds at $W_0$.
- $\neg Y$ holds at every world, each having finitely many individuals (the model's recorded argument
  `finitely-many-individuals`).
- $\neg G(s)$ holds at every world. At $W_k$ with $k$ odd, $s$ is false. At $W_k$ with $k$ even, the
  singleton $q$ of the identity of $W_k$ is a proposition there (the model is full) and is true; the world
  $f_{k,k+1}$ has $\neg s$, the world $f_{k,k+2}$ after it has $s$, and $q$ is not possible there, since no
  arrow returns to $W_k$. This is the model's recorded argument `irrecoverability-even-stages`, applied at
  every stage.

So $s\land\Box K$ holds at $W_0$.

**$Y$ is consistent with C.** It holds in [full-henkin-infinite-base](full-henkin-infinite-base.html).

## 5. The contradiction

Maximalism (pure), in its possibility form, gives $\Diamond t$ and $\Diamond Y$, so $P$ is true. The
instance of Irrecoverability at $P$ gives $\Diamond G(P)$, so some world has $G(P)$, hence $P$, hence
(Section 3) $\neg G(P)$. $\blacksquare$

## Remarks

1. Why the second disjunct. The sentence $t$ alone would do if it were true: by Case 1, $t\to\neg G(t)$
   (the same computation with $\Diamond t\land\Diamond Y$ dropped; this is the observation that a
   counterexample to Irrecoverability, strengthened by "necessarily, $s$ is a counterexample", is
   self-propagating). But Maximalism gives only possibilities, and a possible $t$ does not make the actual
   world a counterexample. The disjunct $\Diamond t\land\Diamond Y$ adds the actual world to $P$ while
   keeping every $P$-world a counterexample: from the actual world one can enter the region where $t$ is
   lost and regained, and inside that region $Y$ is impossible, so the actual truth $\Diamond Y$ cannot be
   recovered there. This mirrors the failure of Irrecoverability at the root of a coalesced sum, where the
   actual-world proposition plays the part of $\Diamond Y$.
2. Consequences. With [grz-implies-irrecoverability](grz-implies-irrecoverability.html), Maximalism (pure)
   refutes Grz; since Maximalism (signature Σ) implies Maximalism (pure), the signature forms follow, and
   the result subsumes the refutation of □Irrecoverability.
3. More generally, the argument shows in C that Irrecoverability implies $\Box\neg t\lor\Box\neg Y$ for any
   closed $s$ and $Y$, with $t$ as above: any theory that makes both $s\land\Box(\neg G(s)\land\neg Y)$ and
   $Y$ possible refutes Irrecoverability.
