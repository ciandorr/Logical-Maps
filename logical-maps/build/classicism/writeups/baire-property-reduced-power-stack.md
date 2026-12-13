# Reduced-power stack: ZF + DC + Baire property

The structure of [[reduced-power-stack]], built in ZF together with the axiom of dependent choices
(DC) and the hypothesis that every set of reals has the property of Baire (BP). Construction and
proofs by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026, on Cian Dorr's
suggestion that a model of the finiteness principles built without the axiom of choice should refute
the choice principles. Nothing here has an independent checker or a Lean verification.

Shelah (*Can you take Solovay's inaccessible away?*, 1984) showed that ZF + DC + BP is consistent if
ZF is. (Solovay's model, from an inaccessible, also satisfies it.) So the verdicts below are
relative-consistency claims of the same standing as those of a model built in ZFC.

## Why the stack's verdicts survive

The definitions and proofs are those of the [[reduced-power-stack]] write-up; we check where they
use choice.

- *The structure and the model of C.* A forecast is an equivalence class of functions
  $\mathbb N^+\to\mathcal P(A_\tau)$. The entrance $h_n$, application and the denotations of
  abstracts are defined by computing with representatives, and the write-up shows that any two
  representatives give the same class. So each is defined outright as "the class obtained from any
  representatives"; no representative has to be chosen. The transport lemma, the truth conditions,
  substitution, β, η and Logical Equivalence are inductions over terms and use no choice.
- *Necessity and finiteness.* The lemma on necessity is a computation. The lemma on finiteness
  identifies the numerals with the finite cardinalities; "finite" in the metatheory means "in
  bijection with some $k\in\omega$", and the argument is unchanged.
- *Finite Inextensibility.* Case 1 fixes one index at a time and needs one element of a nonempty
  set for each, which is not a choice of a sequence. Case 2 chooses distinct
  $\bar x_n$ in an infinite extension $E$ and, for each $n$, some $\bar b_n\in G(n)$ with
  $j\bar b_n=\bar x_n$. Under DC every infinite set has a countably infinite subset, and countable
  choice gives the $\bar b_n$.
- *Finite Weak Rigidity.* It takes distinct $\bar e_1,\bar e_2,\ldots$ in an infinite extension,
  again given by DC; the $N_k$ are least numbers and $k(n)$ is defined outright.
- *Atoms, Strong Actuality, Countable Boolean Completeness at $t$, .2 and McKinsey.* These are
  explicit constructions and use no choice. (The partition of the positive integers into infinitely
  many infinite sets is explicit.)

The arguments for Transversal Choice and Intensional Choice in [[reduced-power-stack]] do use the
axiom of choice, and do not carry over. Transversal Choice and Relational Choice fail here, as follows.
Intensional Choice is not settled.

## Relational Choice fails

Write $E_0$ for the equivalence relation on $2^\omega$ of eventual agreement: $a\,E_0\,b$ iff
$a(m)=b(m)$ for all but finitely many $m$.

**Lemma.** Under ZF + DC + BP, no set $V\subseteq2^\omega$ meets every $E_0$-class in exactly one point.

*Proof.* Let $\Gamma$ be the countable group of finite subsets of $\omega$ under symmetric difference,
acting on $2^\omega$ by flipping the coordinates in the set. Its orbits are the $E_0$-classes, and
the action is free. If $V$ were such a transversal, the translates $gV$, $g\in\Gamma$, would be
pairwise disjoint and cover $2^\omega$. By the Baire category theorem for $2^\omega$ (with countable
choice, a countable union of meagre sets is meagre) some $gV$, and hence $V$, is not meagre. Having
the property of Baire, $V$ is comeagre in some basic open set $N_s$. Let $k\ge|s|$ and $g=\{k\}$;
$g$ maps $N_s$ onto itself, so $gV$ is comeagre in $N_s$ as well, and $V\cap gV\ne\emptyset$,
contrary to disjointness. $\square$

Now embed $2^\omega$ in the propositions. For $a\in2^\omega$ let $c(a)$ be the proposition whose layer
$m$ has truth value $a(m)$ and forecast constantly false. Then $c$ is injective. For an $E_0$-class
$C$ let $A_C$ be the uniform property of propositions $u(c[C])$, whose every layer is
$(c[C],[s\mapsto c[C]])$; it is defined outright from $C$.

Let $U$, of type $(tt)\,t\,t$, have as layer-0 extension the set of pairs $(A,p)$ such that either
the layer-0 extension $E^A_0$ is not of the form $c[C]$ for an $E_0$-class $C$, or it is and
$p\in E^A_0$; its other layers may be anything, say the same. Since layer-0 extensions are arbitrary
sets, $U$ is an entity, and $(U\cdot A)\cdot p$ is true iff $(A,p)\in E^U_0$. So $U$ is serial: a
property $A$ whose extension is some $c[C]$ is related to its members, and any other to everything.

Suppose $S\le U$ were a functional subrelation in the sense of Relational Choice; both conditions
concern only layer-0 extensions. For each class $C$ there is then exactly one $p$ with
$(A_C,p)\in E^S_0$, and $p\in c[C]$, so $p=c(a)$ for exactly one $a\in C$. Hence

$$
V:=\{a\in2^\omega:(A_{[a]},c(a))\in E^S_0\}
$$

meets each $E_0$-class in exactly one point, contrary to the lemma. So Relational Choice fails, at
the types $tt$ and $t$; by the recorded implication from Transversal Choice to Relational Choice,
Transversal Choice fails as well. (Directly: an equivalence relation whose layer-0 extension is
$E_0$ transported by $c$, together with the identity elsewhere, has no transversal.)

## What it settles

The model has Finite Weak Rigidity and Finite Inextensibility, both necessary, and has infinitely
many propositions. So neither Finite Weak Rigidity nor □Finite Inextensibility (nor □Finite
Weak Rigidity) implies Relational Choice or Transversal Choice, or Well-Ordering and its relatives.

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C; §2.3, pp. 31–33, choice
