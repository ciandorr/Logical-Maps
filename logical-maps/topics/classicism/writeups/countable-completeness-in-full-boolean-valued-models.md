# Countable Boolean Completeness in full Boolean-valued models

*Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.*

The members of the group [full Boolean-valued models](full-boolean-valued-atom-and-atomless.html) take
the propositions to be the elements of $B=\mathbf 2\times A$ for a complete Boolean algebra $A$, every
relational type $\tau\ne e$ the full space of functions from its argument tuples into $B$, quantifiers
meets and joins, identity crisp, $\Box p$ the claim $p=\top$, and truth the value of the first
coordinate (the atom $a=(1,0_A)$). Write $\pi,\rho$ for the two coordinate projections. Since
$\le_\tau$ is defined from identity, $[\![y\le_\tau z]\!]$ is $\top$ if $y\le z$ pointwise in the
algebra and $\bot$ otherwise; each $D_\tau$ is a complete Boolean algebra under the pointwise order.

Two criteria on $A$ decide $\Box$Countable Boolean Completeness:

* if forcing with $A$ adds a real, $\Box$Countable Boolean Completeness (type $t$) fails, already at
  $\sigma=t$;
* if forcing with $A$ adds no countable sequence of ground elements ($A$ is $(\omega,\infty)$-distributive),
  $\Box$Countable Boolean Completeness holds at every relational type.

Read in the forcing extension, the first says that the ground algebra $\check A$ is not countably
complete in $V[G]$ once there is a new real, and the second that it, and every $\check D_\tau$, stays
countably complete when there is no new countable set of ground elements. The unboxed principle holds
in every member, as it must: below the atom every countable family of partitions is refined by the atom
itself, so the second argument, applied below $a$, needs no hypothesis on $A$.

## Numbers and countability

At any type $\sigma$ the numerals $\bar n:=\operatorname{Suc}_\sigma^n\mathbf 0_\sigma$ are elements of
$D_{\nu_\sigma}$ and $[\![\mathbb N_\sigma\bar n]\!]=\top$ by induction on $n$. The crisp characteristic
function of the set of numerals is inductive, with value $\top$, so $[\![\mathbb N_\sigma Z]\!]=\bot$
for every other $Z$. Hence a quantifier $\exists n\in\mathbb N_\sigma$ is the join over the numerals. At
$\sigma=t$ the numerals are pairwise distinct, since $B$ is infinite and $\bar n$ holds with value
$\top$ of the crisp characteristic function of an $n$-element set and with value $\bot$ of that of an
$m$-element one for $m\ne n$ (the argument for the Axiom of Infinity (type $t$) in the members).

## Failure when $A$ adds a real

Suppose forcing with $A$ adds a real. In Boolean terms: there are $c_n\in A$ ($n\in\omega$) and a
nonzero $d_0\in A$ such that no nonzero $d\le d_0$ *decides* every $c_n$, i.e. lies below $c_n$ or below
$\neg c_n$ for each $n$ (take $c_n=[\![\check n\in\dot r]\!]$ for a name $\dot r$ of the new real and
$d_0=[\![\dot r\notin\check V]\!]$). Let $(a_n)$ be pairwise disjoint nonzero elements of $A$ (any
infinite Boolean algebra has them).

Put $w_n:=(0,a_n)\in B=D_t$ and let $X\in D_{tt}$ have $X(w_n):=(0,c_n)$ and $X(r):=\bot$ for every
other $r$. Let $R\in D_{t\nu_tt}$ be the crisp relation pairing $w_n$ with $\bar n$ and nothing else.
For $y,z$ with $X(y),X(z)\ne\bot$ we have $y=w_m,z=w_k$, and $[\![\exists n\in\mathbb N_t\,.\,Ryn\land
Rzn]\!]$ is $\top$ if $m=k$ and $\bot$ otherwise, since the numerals at $t$ are distinct. So
$[\![\operatorname{Ctbl}_{t,t}(X)]\!]=\top$.

For $q\in B$ write $S_q:=\{n: w_n\le q\}$; for $q=(i,b)$ this is $\{n:a_n\le b\}$. The value that $q$
is an upper bound of $X$ is
$$u(q):=\textstyle\bigwedge_{r\not\le q}\neg X(r)=\bigl(1,\ \bigwedge_{n\notin S_q}\neg c_n\bigr),$$
monotone in $q$. The value of $\operatorname{LUB}_t(p,X)$ is $\bigwedge_q\bigl(u(q)\leftrightarrow[\![p\le
q]\!]\bigr)=u(p)\land\bigwedge_{q\not\ge p}\neg u(q)$. Suppose $d:=\rho[\![\operatorname{LUB}_t(p,X)]\!]\land
d_0\ne0$ for some $p=(i,b)$. Then $d\le\neg c_n$ for every $n\notin S_p$. For $m\in S_p$ let
$q:=(i,b\land\neg a_m)$. Then $q\not\ge p$, as $0\ne a_m\le b$, and, the $a_n$ being disjoint,
$S_q=S_p\setminus\{m\}$; so $d\le\rho\neg u(q)=c_m\lor\bigvee_{n\notin S_p}c_n$, and with the previous
inequalities $d\le c_m$. So $d$ decides every $c_n$, which is impossible. Hence
$\rho[\![\operatorname{LUB}_t(p,X)]\!]\land d_0=0_A$ for every $p$, and so
$\rho[\![\exists p\,.\,\operatorname{LUB}_t(p,X)]\!]\land d_0=0_A$. The closed instance
$\forall X\,.\,\operatorname{Ctbl}_{t,t}(X)\to\exists p\,.\,\operatorname{LUB}_t(p,X)$ of Countable Boolean
Completeness (type $t$) therefore has $\rho$-value at most $\neg d_0\ne1_A$: it is not $\top$, and its
box is $\bot$.

In forcing terms: in $V[G]$ with a new real $r$, the countable set $\{a_n:n\in r\}$ has no supremum in
$\check A$, since a supremum $p$ would make $\{n:a_n\le p\}$ the least ground set containing $r$, which
is $r$ itself.

This is the calculation behind the recorded failures of $\Box$Countable Boolean Completeness in the
members whose algebra adds a Cohen real, which are already stated at $\sigma=\tau=t$; here it is made
for an arbitrary algebra adding a real, and recorded at type $t$.

## Holding when $A$ adds no countable sequences

Suppose forcing with $A$ adds no countable sequence of ground elements; in Boolean terms, for every
nonzero $d\in A$ and every countable family of partitions of $d$ there is a nonzero $d'\le d$ below one
member of each. Then $B=\mathbf 2\times A$ has the same property: for $d\in B$ with $\pi(d)=1$ take
$d'=a$, otherwise work in $A$.

Fix a relational type $\tau\ne e$, a counting type $\sigma$, and $X\in D_{\tau t}$. Let
$R\in D_{\tau\nu_\sigma t}$ and let $e$ be the value of
$\forall y\,z\,.\,Xy\land Xz\to\bigl((\exists n\in\mathbb N_\sigma\,.\,Ryn\land Rzn)\leftrightarrow y=z\bigr)$.
It suffices to show $e\le[\![\exists y\,.\,\operatorname{LUB}_\tau(y,X)]\!]$, and for that, that below every
nonzero $d\le e$ there is a nonzero $d'$ below the right-hand side. From $e$: for $y\ne z$ and each
numeral $\bar k$, $e\land X(y)\land R(y,\bar k)\land X(z)\land R(z,\bar k)=0$; and, taking $z=y$,
$e\land X(y)\le\bigvee_kR(y,\bar k)$. So for each $k$ the elements $d\land X(y)\land R(y,\bar k)$, for
$y\in D_\tau$, together with $d\land\neg\bigvee_y(X(y)\land R(y,\bar k))$, form a partition $W_k$ of $d$
(dropping zeros). Let $d'\le d$ be nonzero and below one member of each $W_k$. Let $K$ be the set of $k$
with $d'\le X(y_k)\land R(y_k,\bar k)$ for some (necessarily unique) $y_k$, let $Y_0:=\{y_k:k\in K\}$, a
countable set in the universe of the construction, and let $p$ be its supremum in $D_\tau$.

* $d'\le u(p)$, the value that $p$ is an upper bound: if $r\not\le p$ then $r\notin Y_0$, and
  $d'\land X(r)\le\bigvee_kd'\land X(r)\land R(r,\bar k)$, where each term is $0$: for $k\in K$ because
  $d'\le X(y_k)\land R(y_k,\bar k)$ with $y_k\ne r$, and for $k\notin K$ by the choice of $d'$. So
  $d'\le\neg X(r)$.
* $d'\le\neg u(q)$ for every $q\not\ge p$: some $y_k\in Y_0$ has $y_k\not\le q$, and
  $\neg u(q)=\bigvee_{r\not\le q}X(r)\ge X(y_k)\ge d'$.

As in the previous section $[\![\operatorname{LUB}_\tau(p,X)]\!]=u(p)\land\bigwedge_{q\not\ge p}\neg u(q)\ge d'$.
So every instance of Countable Boolean Completeness has value $\top$, and the principle holds
necessarily, at every relational type.

## Open between the criteria

The criteria leave only algebras that add no real but add a countable sequence of ordinals (such as
Namba forcing under CH). The first argument needs a ground family of pairwise disjoint elements indexed
by the ground set of which the new countable set is a subset; whether $\check A$ can stay countably
complete in $V[G]$ while $A$ is $(\omega,2)$- but not $(\omega,\infty)$-distributive was not settled.
No member of the group has such an algebra.
