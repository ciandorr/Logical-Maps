# Finitude ∧ Atoms are self-atoms (type t) ⇒ Irrecoverability

<p class='cert'>Result — Source: Misc.; produced by Cian Dorr, 9 December 2026; the premise Atoms are self-atoms (type t) made explicit by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.
- **Atoms are self-atoms (type t).** Every atom is a self-atom: necessarily, if it is true, it is an atom.

## Conclusion

- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Proof

Finitude gives Atomicity at type $t$ ([[finitude-implies-necessary-atomicity]] with T). Write $b\preceq c$ for $b\le\Diamond c$. On atoms it is reflexive, by T, and transitive: if $b\le\Diamond c$ and $c\le\Diamond d$, then $\Diamond c\le\Diamond\Diamond d$ by K and 4, so $b\le\Diamond d$.

Let $p$ be true, so not bottom. The atoms below $p$ form a nonempty property, finite by Finitude. Order it strictly by $b\prec c$ when $b\preceq c$ and not $c\preceq b$, a transitive and antisymmetric relation; by [[finite-subrelations-and-minimal-instances]] (part 3, applied to the converse order) some atom $a\le p$ is maximal: (1) every atom $c\le p$ with $a\preceq c$ has $c\preceq a$.

(2) $a\le\Box(p\to\Diamond a)$. Let $t:=p\land\neg\Diamond a$. The atom $a$ settles $\Diamond t$, so $a\le\Diamond t$ or $a\le\neg\Diamond t$. Suppose $a\le\Diamond t$. Finitude gives Boolean Completeness, so $t$ is the join of the atoms below it (the meet of $t$ with the negation of that join has no atom below it, so is bottom); that property is finite, and $\Diamond$ distributes over its join, by induction on its cardinality from $\Diamond(x\lor y)=\Diamond x\lor\Diamond y$. If $a\le\neg\Diamond c$ for every atom $c\le t$, then $a$ is below the negation of that join of possibilities, against $a\le\Diamond t$ and $a$ not bottom. So $a\preceq c$ for some atom $c\le t\le p$, and (1) gives $c\le\Diamond a$; but $c\le t\le\neg\Diamond a$, and $c$ is not bottom. So $a\le\neg\Diamond t$, which is $a\le\Box(p\to\Diamond a)$.

(3) $a\le\forall q\,.\,q\to\Box(\neg p\to\Box(p\to\Diamond q))$. Reason under the box: assume $a$, and let $q$ be true. By Atoms are self-atoms (type $t$), $a$ is a self-atom, so, being true, it is an atom, and it settles $q$: $a\le q$, since $a\le\neg q$ would make $q$ false. Since $a\le q$ is necessary when true, by 4, $\Diamond a\to\Diamond q$ holds necessarily. By (2), which holds here by 4, $\Box(p\to\Diamond a)$, so $\Box(p\to\Diamond q)$, and by 4 $\Box\Box(p\to\Diamond q)$, which gives $\Box(\neg p\to\Box(p\to\Diamond q))$.

With $a\le p$, (3) gives $a\le p\land\forall q\,.\,q\to\Box(\neg p\to\Box(p\to\Diamond q))$. The atom $a$ is not bottom, so it is possible, and so is this conjunction: Irrecoverability at $p$.

## Notes

Cian Dorr proposed that Finitude implies Irrecoverability by this argument. The premise that atoms are self-atoms is used only in (3), where $a$, assumed true, must settle an arbitrary truth $q$: Irrecoverability's inner quantifier ranges over propositions that an atom need not settle once it is no longer evaluated where it was chosen. [[full-two-object-retract-at-w1]] satisfies Finitude and refutes Irrecoverability, and there the atom $\{k\}$ is not an atom where it is true.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/finitude-and-atoms-are-self-atoms-t-imply-irrecoverability.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
