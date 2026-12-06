# Necessary Transversal and Necessity of Analysis imply Necessity of Arithmetic

Fix a counting type $\sigma$, let $\nu=(\sigma t)t$ and $\tau=\nu t$, and fix
an arithmetical sentence $A$ at $\sigma$. Let $A^\dagger$ be its translation
into a first-order analytical sentence that mentions only the numbers, zero,
successor, sum and product of a real number structure. We show in C that
Transversal for properties of $\nu$, together with $I_\sigma$, gives a real
number structure $\mathfrak R$ at $\tau$ with $A\leftrightarrow A^\dagger(\mathfrak R)$.

**Numbers.** Assume $I_\sigma$; then $I^*_\sigma$, by the equivalence in C.
Write $N$ for the Frege numbers at $\sigma$, and for $n\in N$ let
$h_n=\lambda m^\nu.\,m=n$ be a number of type $\tau$; applying $h_n$ to $n$
shows that distinct numbers have distinct haecceities. The zero is $h_0$, and
$h_n$ has successor $h_{Sn}$. Pulling back along $n\mapsto h_n$ takes inductive
properties to inductive properties, so this is a Peano system.

**Reals.** Transversal provides a representative of each class of coextensive
properties of $\nu$. Take as reals the representatives that hold only of
members of $N$, and let $h_n$ be a member of such a real $x$ just when $xn$.
Two reals with the same members are coextensive, and as both are
representatives they are identical. For fullness, given a property $Y$ of type
$\tau t$, the representative of $\lambda n.\,Nn\land Y(h_n)$ is a real with
exactly the members $h_n$ with $Y(h_n)$. So this is a real number structure at
$\tau$.
[Local construction](analytic-necessitism-and-transversal-imply-arithmetic-necessitism.html) ·
[Peano and real structures](../index.html#background/arithmetic)

**Translation.** The bijection $n\mapsto h_n$ preserves zero and successor.
It preserves sum because both sum relations satisfy the same recursion, which
by Peano induction on the second argument has a unique solution; and it
preserves product likewise, by the recursion through sum. Equivalently, the
inductive definitions of these relations pull back and push forward along the
bijection. The terms of $A$ are built from number variables, zero and successor, and the bijection is
onto, so the quantifiers over numbers correspond too. By induction on formulas,
$A\leftrightarrow A^\dagger(\mathfrak R)$.

**Conclusion.** By the Necessity of Analysis at $\tau$, either necessarily every
real number structure at $\tau$ satisfies $A^\dagger$, or necessarily every one
satisfies $\neg A^\dagger$. Since Transversal is necessary, the construction
shows that necessarily, if $I_\sigma$ then $A$ agrees with $A^\dagger$ in some
real number structure at $\tau$. So $\Box(I_\sigma\to A)\lor\Box(I_\sigma\to\neg A)$.
Varying $A$ and $\sigma$ gives the full schema.

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 26 November 2026. Two additional GPT-6 agents independently checked the ordinary argument.

## Paper references

- **Formulation: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — Definitions 3–9, arithmetical sentences and their interpretation
