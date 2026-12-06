# Analytic Necessitism and Countable Boolean Completeness imply Arithmetic Necessitism

Fix a type $\sigma$, assume $\Box I^*_\sigma$, and write $N$ for the Frege
numbers, of type $\nu=(\sigma t)t$. We build a real number structure at
$\tau=\nu t$, using only the unboxed instance of Countable Boolean
Completeness that counts at $\sigma$ and takes least upper bounds at $\tau$.
Analytic Necessitism at $\tau$ then gives Arithmetic Necessitism at $\sigma$
as in the Transversal case.

**Haecceities.** For $n\in N$ put $h_n=\lambda x^\nu.\,x=n$. Since
$\Box I^*_\sigma$, distinct numbers are necessarily distinct, by Goodsell's
Lemma 4 ([Goodsell's guarded numerical distinctness lemma](countable-boolean-completeness-implies-necessity-of-arithmetic.html)).
So $h_m\le\neg h_n$ for distinct $m,n\in N$. Applying $h_n$ to $n$ shows that
distinct numbers have distinct haecceities.

**Codes for properties of numbers.** Given a property $A$ of type $\nu t$, let
$$
 H_A\ :=\ \lambda w^\tau.\,\exists n.\,Nn\land An\land w=h_n.
$$
The relation $\lambda w\,n.\,Nn\land An\land w=h_n$ injects the instances
of $H_A$ into the numbers, so $H_A$ is countable relative to $\sigma$, and
Countable Boolean Completeness gives it a least upper bound $J_A$. For each
$m\in N$, $J_A m\leftrightarrow Am$: if $Am$ then $h_m\le J_A$, so $J_A m$;
if $\neg Am$, every instance of $H_A$ lies below $\neg h_m$, so $J_A\le\neg h_m$
and $\neg J_A m$. If $A$ and $B$ agree on $N$, then $H_A$ and $H_B$ are
coextensive, so they have the same upper bounds, and $J_A=J_B$ by
antisymmetry.

**The structure.** The numbers are the $h_n$ for $n\in N$, with zero $h_0$ and
successor $h_n\mapsto h_{Sn}$. If $Y$ holds of $h_0$ and is closed under this
successor, then $\lambda n.\,Y(h_n)$ is inductive for $N$, so the Peano
axioms carry over. The reals are the $x$ with
$\exists A.\,\operatorname{LUB}_\tau(x,H_A)$, and $h_n$ is a member of $x$
just when $xn$. Reals with the same members are codes $J_A$, $J_B$ with $A$
and $B$ agreeing on $N$, so they are identical. For fullness, given a property
$Y$ of type $\tau t$, $J_A$ for $A=\lambda n.\,Y(h_n)$ has exactly the
members $h_n$ with $Y(h_n)$. (The definition allows a number to be a real.)

So there is a real number structure at $\tau$, and hence possibly one, and the
[matching lemma](analytic-necessitism-and-transversal-imply-arithmetic-necessitism.html#matching-numbers)
gives Arithmetic Necessitism at $\sigma$.
