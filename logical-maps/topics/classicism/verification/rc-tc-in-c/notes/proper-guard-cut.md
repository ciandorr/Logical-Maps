# A proper cut of labels, even for persistent well-orders

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This explicit model tests the preceding guard argument. It satisfies **both** RC and TC. All cardinal and ordinal constructions of the model are external in ZFC.

## Result

Let $\kappa$ be any infinite initial ordinal and take an ordinal $\lambda>\kappa$. There is an action model of C with an internal well-order $r$ of the whole individual type, externally of length $\lambda$, for which
$$
 \{a:\exists p\,(p\land A_{r_p}(a))\}=\{\alpha:\alpha<\kappa\}.
$$
Here $A$ denotes modal accessibility, $r_p(b,a)=p\land r(b,a)$, and $\kappa$ on the right is literally the initial segment of the individual order. The order and field are given by closed-under-transport parameters, and all strict comparisons persist. The order has an actually isomorphic presentation with **every label modally accessible without a guard**. Thus even the existence of such an isomorphism does not give a guard working on the original labels.

## Construction

Use the one-object monoid of all strictly increasing self-maps of $\lambda$ acting on the individuals $\lambda$. At every relational type, including propositions, admit all profiles pinned by fewer than $\kappa$ individuals, in the sense of [Logical Maps, Models](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/background/models.md). This is the ideally full construction of *Classicism*, Appendix D. For clarity, the extension of a profile at arrow $h$ may depend on $h$ only through the values of $h$ on a chosen pinning set. The transport along $f$ has extension at $h$ given by the old extension at $hf$.

The sets of size $<\kappa$ are closed under finite unions, subsets and direct images. For a profile pinned by $S$, two arrows agreeing on $S$ give the same transported entity, since arbitrary postcomposition preserves their agreement. Consequently evaluation of a term with given parameters has a profile pinned by the finite union of the pins of its parameters, using singleton pins for individuals. This is also the direct closure argument supporting the ideally full construction. No $\kappa$-sized union of pins is used. At each type, every fixed extension on the domain at the object can be represented by a constant profile, pinned by the empty set. External choice gives RC and TC at the evaluation point.

Take $r$ to have constant extension the ordinal order. All arrows fix this relation as an entity, and strict comparisons persist because the arrows are increasing. Quantification at the object tests every subset, so this is genuinely well-ordered externally as well as internally.

## The lower bound

For $a<\kappa$ take $p$ to consist of arrows fixing all individuals $\le a$. This is a true proposition with an allowed pin. For each $b\le a$ prove $A_{r_p}(b)$ by external induction. To apply modal progressivity consider any arrow $h$ and any predecessor of $h(b)$ under the transported relation. Necessarily $p$ holds there, so $h$ fixes the entire segment and $hp=p$ as a proposition. Also $hr=r$. The predecessor is just a $c<b$, and the induction hypothesis applies with the same relation. This proves the lower bound.

## The obstruction

Fix any true $p$, pinned by $S$ of size $<\kappa$. There is some $y<\kappa$ and an increasing arrow $f$ fixing $S$ with $y<f(y)<\kappa$. For $\kappa=\omega$, shift the tail from a finite $y$ above $S\cap\omega$ by one and fix everything from $\omega$ on. For uncountable $\kappa$, choose an interval $[\omega\cdot\xi,\omega\cdot\xi+\omega)$ inside $\kappa$ disjoint from $S$. There are $\kappa$ pairwise disjoint such intervals since $\omega\cdot\xi+\omega<\kappa$ for each $\xi<\kappa$. Send every member of the chosen interval to its successor and leave the rest fixed. Use its first member as $y$. This needs no regularity of $\kappa$.

Define a test predicate $P$ by its profile. Its extension at $h$ is all of $\lambda$ unless $h$ fixes every point of $S$, in which case it is $\lambda\setminus\{y\}$. The omission of $y$ is specified by the extension at the target, **not** by transporting a free individual variable. The profile is pinned by $S$.

This $P$ is modally progressive for $r_p$. To check at an arbitrary arrow $h$, the only possible failure of the conclusion is at $y$ when $h$ fixes $S$. Then $fh$ still fixes $S$, so at the further arrow $f$ the transported $p$ is true, the transported test still excludes $y$, and $y$ is a predecessor of $f(y)$ because $y<f(y)$. Thus the boxed predecessor hypothesis fails at $y$ after $h$. This proves progressivity at every arrow. Yet $P$ fails at $y$ now, so $A_{r_p}(y)$ fails. By heredity all labels $a\ge\kappa$ fail as well. The argument uses a witness admissible in the model rather than the mere presence of an externally descending path.

## Relabeling

For each $a<\lambda$ take the property $N_a$ with constant extension $\{a\}$ at every arrow. These distinct entities are fixed under transport. Use the constant-profile field $\{N_a:a<\lambda\}$ and constant-profile order with $N_b<N_a$ exactly for $b<a$, with no outside edges. All these profiles are admitted. External induction now gives modal accessibility of every $N_a$, since at every arrow all predecessors are precisely the $N_b$ with $b<a$. The graph of $a\mapsto N_a$ is available in current extension by a constant profile, so the orders are internally isomorphic. A term taking $a$ to $N_a$ for every input would commute with transport if it had fixed parameters, which this assignment does not. In fact even an arbitrary term with admissible parameters cannot do this on the entire field: choose an arrow fixing those pins and moving a point as above.

In the case $\kappa=\omega$, the guards fixing the finite pins form a basis under necessary implication. A graph assigning those guards to an admissibly presented well-order exists by unrestricted current extensions. For $\lambda=\omega+1$ the basis is countable. So even the countable-basis hypothesis with a graph, combined with accessibility after relabeling, need not make the original cut the whole field.
