# Truth-value tests and a Boolean-valued model

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

Continue with $B,M,v$ and the trace interpretation of the earlier-elements note. Section 1 also works directly in any evaluation model with its original quantifiers. Sections 2–4 use the special earlier subalgebra and the full selector schema.

## 1. Testing a join

Let $L=B_{\sigma t}$ with necessary inclusion and let $A$ be the Boolean interval below $v$ in $B_t$. Its order is $p\le q$ iff $\Box(p\to q)$. Work in the interval of predicates bounded by $v$. For $N,a\in L$ put
$$
 \langle N,a\rangle=\exists x(Nx\land ax)
$$
as an old proposition. The quantifier inside this term is the original one in $M$. If $a\le v$ this value lies in $A$. For $Z$ a family of such $a$ and $S\le v$,
$$
 S=\bigvee Z\quad\Longleftrightarrow\quad
 \forall N\in L,\quad \langle N,S\rangle=\bigvee_{a\in Z}\langle N,a\rangle.
$$
Indeed $\langle N,a\rangle\le p$ iff $a\le\lambda x.(Nx\to p)$, so every existing join is preserved. Conversely, testing against $\neg S$ shows all $a\in Z$ are below $S$. Testing against $\neg U$ for any upper bound $U$ shows $S\le U$. Intersecting with $v$ reduces arbitrary upper bounds to the interval, so the interval and full-algebra joins agree.

Apply this criterion to the earlier-elements tower $T$, or equivalently to its family of disjoint differences. Either:

* For some $N$ the indicated join of propositions fails. With the differences one gets a family in $A$ indexed by an admitted well-order, each proper segment having a join. These truth values need not be disjoint if $N$ can have several simultaneous instances.
* All the joins exist, defining in the trace structure an actual single-valued graph $F:L\to A$ by the expression on the right. No element $S$ represents $F$ by $N\mapsto\langle N,S\rangle$.

Such a graph satisfies
$$
 F(N\lor H)=F(N)\lor F(H),\qquad
 F(\lambda x.\,p\land Nx)=p\land F(N),\qquad
 (\forall x(Nx\to Hx))\le(F(N)\to F(H)).
$$
For the last assertion put $c=\forall x(Nx\to Hx)$. Each $\langle N,a\rangle\le(c\to F(H))$, whence $F(N)\le(c\to F(H))$. The other two follow by the laws for joins with finite unions and restriction by a fixed Boolean value. In fact $F$ preserves every existing join in $L$. If $N$ is the join of $N_i$ and $p$ bounds the $F(N_i)$, then $p$ bounds every $\langle N_i,a\rangle$. It therefore bounds $\langle N,a\rangle$ for each $a$ by the criterion in the other argument. It bounds $F(N)$, and monotonicity gives the converse inequality.

The second case identifies a specific failure of representability. The graph of $F$ in the trace model has a unique regular code. This does not supply a term with those outputs on arbitrary arguments at all points of $M$.

## 2. Testing by variable individuals alone

A name of type $\tau$ is an old $N:\tau t$ which is empty outside $v$ and necessarily has exactly one instance at active points. Define $[N=H]=\langle N,H\rangle$ for two names of the same type. This records coincidence of their current outputs, and is different in general from identity of the predicates. For names $N,H$ the restriction law above implies
$$
 [N=H]\le(F(N)\leftrightarrow F(H)).
$$

The criterion of §1 remains valid if only names of type $\sigma$ are used as tests. More generally, for any old $P:\tau t$ there is a name $N$ such that
$$
 \langle N,P\rangle = v\land\exists x\,P(x).
$$
Apply the fixed $K_\tau$ to $\lambda x.(Px\lor\neg\exists y\,Py)$ and restrict the output row to $v$. This is an old term, the input is always instantiated, and the selector works at every active point. The equality is by necessary equivalence. Thus to refute $a\le S$ or $S\le U$ one can use a name for a point of $a\setminus S$ or $S\setminus U$ whenever possible, with a default elsewhere. In the first case $\langle N,a\rangle\not\le\langle N,S\rangle$ and in the second $\langle N,S\rangle\not\le\langle N,U\rangle$.

Consequently we have a stronger alternative using only names. Either **a disjoint family of propositions has no join**, or **a function on names respecting coincidence has no representing predicate**. For a single name $N$ the truth values testing the pairwise disjoint differences are themselves disjoint. Their proper initial joins exist by §1. If all name tests have joins, the restricted function respects coincidence by the same last-inequality argument as in §1, which only requires existence of the two joins involved. Also $F$ respects every mixture that exists: if $N$ has the same output as $N_i$ on condition $p_i$, then $p_i\land F(N)=p_i\land F(N_i)$, directly by the coincidence inequality.

## 3. Changing the truth assignment

The following construction works for **every** external ultrafilter $U$ on $A$, without a completeness or genericity assumption. It uses ordinary external mathematics. Quotient the names of each type by $N\sim H$ iff $[N=H]\in U$. For a typed term $t(\bar x)$ and input names $\bar N$, take as output name
$$
 t^\#(\bar N)(y)=v\land\exists\bar x\,
      \big(\bigwedge_i N_i(x_i)\land y=t(\bar x)\big).
$$
All arguments other than the indicated variables must be old parameters. This is an old term and is a name by the defining conditions. For a formula $\phi$ put
$$
 [\phi](\bar N)=v\land\exists\bar x\,
      \big(\bigwedge_i N_i(x_i)\land \phi(\bar x)\big).
$$
The Boolean value for the assertion of a proposition name $P$ is $v\land\exists p(Pp\land p)$. Define truth by membership in $U$.

At every active point there is exactly one input tuple, so the following are necessary identities after the outer guard. Coincidence is an equivalence relation at each point. Coincident inputs give coincident outputs and equal truth values there. The term construction commutes up to necessary coextension with composition of terms and evaluates the truth of formula terms by the displayed formula. In particular:
* All operations are well-defined on the quotient. The equations for substitution, beta and eta, the Boolean and Classicist identities and the original identity rules hold pointwise on active inputs and hence in the quotient. Equivalently use the term-algebra presentation with a symbol for every typed term and its context.
* The formula for equality of two inputs has value $[N=H]$, so truth of equality is precisely identity in the quotient. Finite truth operations are the Boolean operations in $A$, including complement relative to $v$. Membership in $U$ is therefore classical on them.
* For $\exists z^\tau\,\phi(\bar x,z)$, every name instance is below the existential value. One instance attains the entire value. Use the term
$$
 W(y)=v\land\exists\bar x\left(\bigwedge_iN_i(x_i)\land
 K_\tau(\lambda z.\,\phi(\bar x,z)\lor\neg\exists w\,\phi(\bar x,w),y)\right).
$$
The graph notation here denotes iterated application. This is one old name by the uniform active selector condition. At each active point it provides an instance if the existential is true, and a default otherwise. Thus $[\phi](\bar N,W)=[\exists z\,\phi](\bar N)$. This proves the Tarski clause for existential quantification in both directions, with the universal clause following by negation.

We have a BBK model satisfying C. Every old parameter $a$ denotes the class of the name $\lambda x.\,v\land x=a$. The uniform active hypotheses for $R$ and each $K_\tau$ have value $v$. Hence every quotient satisfies all the selector instances and fails TC for that $R$. This argument is conditional on the earlier model: the Boolean algebra, names, and operations used in it were obtained **from** a hypothetical separation.

## 4. The role of the earlier elements

The map of $B$ by constant names is injective in each quotient: distinct old parameters are necessarily distinct at active points by recurrence of their inequality. The map respects all term operations. For the ultrafilter of actual truth on $A$, evaluation of each name at the starting point maps the quotient elementarily into $M$, by the Boolean-value construction. Its image is exactly the elementary substructure generated from $B$ by definable witnesses. In one direction the $K_\tau$ give such witnesses for every formula. In the other direction each old name's unique instance is definable in $M$ over the old name itself.

More generally every later active point defines a truth ultrafilter by evaluation after transport, and gives the same elementary embedding into that point's structure. For formulas with static old parameters, $\Box_v\phi$ holds in $M$ iff $\phi$ holds on the corresponding constant names in every quotient. Indeed this says exactly that $v\land\phi=v$ in the algebra. The statement is about the original guarded box and constant inputs. One cannot compute an arbitrary box at a variable name by retesting that name's changing output at other phases.

## Verification boundary

`TestJoins.lean` proves 14 lemmas including the join criterion for all tests, uniqueness, restriction, finite additivity, conditional monotonicity and the impossibility of a representing predicate for the ordinary tower. They pass both repository audits. The transfer of this algebraic argument to the trace structure, the restriction to names and the ultrafilter construction are mathematical arguments. An inability to recover a global predicate from its values on names remains a possible obstruction.


The 10 theorems of `NameTests.lean` subsequently verified the active choice construction, the name-only join criterion, respect of coincidence and disjointness of the values on a single name. Both audits passed. The external quotient semantics remain a mathematical argument.
