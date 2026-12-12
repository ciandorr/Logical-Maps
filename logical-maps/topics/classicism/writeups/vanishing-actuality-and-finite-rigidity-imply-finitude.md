# Vanishing Actuality and Finite Rigidity imply Finitude

Assume Vanishing Actuality and Finite Rigidity. The conclusion is Finitude: at every tuple of
types $\bar\sigma$, the universal relation $\lambda\bar x^{\bar\sigma}\, .\,\top$ is finite. This is
an original connecting proof by Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 11 December
2026, in answer to his question whether necessary Finite Rigidity implies Finitude. It has no
independent checker and no Lean verification.

## The idea

Vanishing Actuality supplies a proposition $n$ that picks out the actual world and is never true
again once it is false. A relation that is empty wherever $n$ fails then has a free actual
extension that leaves no trace anywhere else. There are as many such relations as there are
actual extensions, and together they form a rigid property: away from the actual world its only
instance is the empty relation. If the type $\bar\sigma$ is infinite this rigid property is
infinite, since each tuple $\bar x$ gives the relation that holds of $\bar x$ alone and only
while $n$ is true.

## The rigid property

Let $n$ witness Vanishing Actuality:

$$
n,\qquad \forall q\, .\,q\to n\le q,\qquad \Box(\Diamond n\to n).
$$

Fix a tuple of types $\bar\sigma$, and write $\tau:=\bar\sigma t$, $\bot_\tau:=\lambda\bar x\, .\,\bot$
and

$$
Y:=\lambda Z^\tau\, .\,\Box(\neg n\to\forall\bar x\, .\,\neg Z\bar x).
$$

The third conjunct of Vanishing Actuality gives

$$
\Box(\neg n\to\Box\neg n). \tag{1}
$$

Two theorems of C, with $n$ and $Z$ free:

**(a)** $\Box\neg n\to(YZ\to Z=\bot_\tau)$. From $YZ$ and $\Box\neg n$, K gives
$\Box\forall\bar x\, .\,\neg Z\bar x$, so $Z$ is necessarily coextensive with $\bot_\tau$, and
[[intensionality-r|Intensionality]] gives $Z=\bot_\tau$.

**(b)** $Y\bot_\tau$, since $\forall\bar x\, .\,\neg\bot_\tau\bar x$ is a theorem.

*Persistence.* $YZ$ is a boxed formula, so $YZ\to\Box YZ$ is an instance of 4, and its
necessitation and generalization is $Y\le\lambda Z\, .\,\Box YZ$.

*Weak inextensibility when $n$ is impossible.* This is a theorem of C:

$$
\Box\neg n\to\operatorname{WeaklyInextensible}(Y). \tag{2}
$$

Assume $\Box\neg n$ and $\forall Z\, .\,YZ\to\Box XZ$. By (b), $\Box X\bot_\tau$. By 4,
$\Box\Box\neg n$, and with the necessitation of (a), $\Box\forall Z\, .\,YZ\to Z=\bot_\tau$. So
$\Box\forall Z\, .\,YZ\to XZ$, which is $Y\le X$.

*Weak inextensibility at the actual world.* Assume $\forall Z\, .\,YZ\to\Box XZ$. T gives the truth
$\forall Z\, .\,YZ\to XZ$, and $n$ entails every truth, so

$$
\Box(n\to\forall Z\, .\,YZ\to XZ).
$$

By (b), $\Box X\bot_\tau$; with (1) and the necessitation of (a),

$$
\Box(\neg n\to\forall Z\, .\,YZ\to XZ).
$$

Together these give $Y\le X$. So $\operatorname{WeaklyInextensible}(Y)$ is true.

*Inextensibility.* Since $\operatorname{WeaklyInextensible}(Y)$ is true, $n$ entails it. And (1)
with the necessitation of (2) gives $\Box(\neg n\to\operatorname{WeaklyInextensible}(Y))$. So
$\Box\operatorname{WeaklyInextensible}(Y)$, which is $\operatorname{Inextensible}(Y)$, and $Y$ is
rigid.

## Its instances

For $\bar x$ of types $\bar\sigma$ put

$$
Z_{\bar x}:=\lambda\bar y\, .\,\bar y=\bar x\land n .
$$

Then $YZ_{\bar x}$ is a theorem, because $\neg n\to\forall\bar y\, .\,\neg(\bar y=\bar x\land n)$ is
one. Since $n$ is true, $Z_{\bar x}\bar x$ holds; so if $Z_{\bar x}=Z_{\bar x'}$ then
$Z_{\bar x'}\bar x$, that is $\bar x=\bar x'$. Hence

$$
G:=\lambda\bar x\,Z\, .\,Z=Z_{\bar x}
$$

is a bijection between $T:=\lambda\bar x^{\bar\sigma}\, .\,\top$ and the subproperty
$Y':=\lambda Z\, .\,\exists\bar x\, .\,Z=Z_{\bar x}$ of $Y$: each $\bar x$ is $G$-related to
exactly one $Z$, each instance of $Y'$ to exactly one $\bar x$.

## Finiteness

Finite Rigidity, at the type $(\tau)t$, makes $Y$ [[finite-relations|finite]], and $Y'$ is finite
by part 1 of [[finite-subrelations-and-minimal-instances]]. It remains to carry finiteness along
$G$, from a property of relations to a relation at $\bar\sigma$. The argument is the induction on
the count indicated in [[finite-relations]]; here it is in full.

*Claim.* Let $V$ be a finite cardinality at a tuple of types $\bar\alpha$. If $VX$ and $H$ is a
bijection between $X^{\bar\alpha t}$ and $X'^{\bar\beta t}$, then $X'$ is finite.

*Proof.* The claim is a property of $V$, so it is enough to prove it for $\mathbf 0_{\bar\alpha}$
and to carry it from $V$ to $\operatorname{Suc}_{\bar\alpha}V$. If $\mathbf 0_{\bar\alpha}X$, then
$X$ has no instance; every instance of $X'$ is $H$-related to one of $X$, so $X'$ has none, and
$\mathbf 0_{\bar\beta}X'$. If $\operatorname{Suc}_{\bar\alpha}(V)$ holds of $X$, take $\bar y$ with
$X\bar y$ and $V(X-\bar y)$, and let $\bar y'$ be the instance of $X'$ that $H$ relates to
$\bar y$. Then $H$ is a bijection between $X-\bar y$ and $X'-\bar y'$, so by the hypothesis on $V$
some finite cardinality $V'$ holds of $X'-\bar y'$, and $\operatorname{Suc}_{\bar\beta}(V')$, which
is a finite cardinality, holds of $X'$ by definition. $\square$

Applied to $Y'$, $T$ and the converse of $G$, the claim makes $T$ finite. The tuple $\bar\sigma$
was arbitrary, so Finitude holds.

## Remarks

The inextensible analogue needs no new argument. Vanishing Actuality gives Inextensible
Comprehension
([[actuality-and-truths-are-nd-necessary-imply-inextensible-comprehension]]), and that with
Finite Inextensibility gives Finitude
([[inextensible-comprehension-and-finite-inextensibility-imply-finitude]]). The witnesses there,
$\lambda\bar z\, .\,n\land X\bar z$, are not persistent, so they are of no use for Finite
Rigidity; the property $Y$ above lives one type up, and its instances are those witnesses.

The same pattern is behind
[[necessary-barcan-and-finite-rigidity-imply-finitude]]: there the universal relation is rigid
because nothing new ever appears; here $Y$ is rigid because, off the actual world, nothing but
the empty relation is left.

A stage of a model at which every relation has a free actual extension that no onward arrow
remembers has Vanishing Actuality. The sites of [[reduced-power-retraction]] are like this: the
return keeps only the return coordinate. A site also has infinitely many propositions, so Finite
Rigidity fails there. A root of that model escapes because an entrance followed by the return
brings its actual extensions back.
