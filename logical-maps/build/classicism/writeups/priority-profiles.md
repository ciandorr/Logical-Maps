# Priority profiles

GPT-6.3 Astra (OpenAI Codex), prompted by Daniel Kodsi, 13 December 2026.

**Claim.** There is a model of Classicism in the relational type system in which every weakly inextensible relation at every finite tuple of types is finite, yet the type of propositions is infinite. In fact the same example satisfies the necessitation of each instance and has no actual-world proposition.

This addresses [Dorr’s conjecture](https://github.com/zwlgzwlg/Logical-Maps/blob/4e4bc21071de81bdce7f3315aaf9bc6f732c35db/logical-maps/topics/classicism/models/finite-weak-inextensibility-without-finitude.yaml). The metatheory is ZFC. The starting points are the [reduced-power stack](https://github.com/zwlgzwlg/Logical-Maps/blob/4e4bc21071de81bdce7f3315aaf9bc6f732c35db/logical-maps/topics/classicism/writeups/reduced-power-stack.md) and the [analysis of the failed constructions](https://github.com/zwlgzwlg/Logical-Maps/blob/4e4bc21071de81bdce7f3315aaf9bc6f732c35db/logical-maps/topics/classicism/writeups/finite-weak-inextensibility-without-finitude.md).

## The question

Call $X$ a tester for $F$ when $X$ holds necessarily of every current member of $F$. Weak inextensibility requires $F\le X$ for every such tester. The difference is in the scope of the box.

$$
\forall X\, .\, (\forall\bar a\, .\, F[\bar a]\to\Box X[\bar a]) \to
\Box\forall\bar a\, .\, F[\bar a]\to X[\bar a].
$$

Finite Weak Inextensibility says every such $F$ is finite. Finitude requires the universal relation at every argument tuple to be finite.

## Idea

Give each relation a finite bound on the indices of moves that can change it immediately. Given $F$ with infinite current extension $E$, take a higher index $j$. Every entrance of index $j$ leaves $F$ unchanged. A new tester $X$ can use that index to omit one member $b_n$ of $E$ at each entrance $n$. For each fixed current tuple we can discard finitely many entrances so that the tuple always passes. No such deletion makes *every* member pass at once.

The issue is what happens after the omission. On entering at index $j$, every tuple becomes insensitive to larger indices until another effective move. Smaller or equal entrances can nest. A matching return restores the entire old tuple. This lets the tester remember an omission safely, including along paths that come back to it arbitrarily often.

## 1. Profiles and equality

Use all finite words in letters $H_{i,n},R_i$ with $i,n\in\mathbb N$, including the empty word $\epsilon$. They are read from left to right. For a function $p$ on words write $p_w(v)=p(wv)$, so $(p_w)_u=p_{wu}$. A letter has index $i$.

For a set $A$, a raw profile is a function $p$ from words to $\mathcal P(A)$ satisfying the following at **every** residual $q=p_w$, including $p$ itself.

1. There is a finite cutoff $c(q)$ such that $q_L=q$ for every letter $L$ of index greater than $c(q)$.
2. $q_{H_{i,n}R_i}=q$ for every $i,n$.
3. $q_{H_{i,n}L}=q_{H_{i,n}}$ whenever the index of $L$ exceeds $i$.

These are exact equalities of whole raw functions. The cutoff can change at each residual. Constant profiles exist for every value in $\mathcal P(A)$.

Call a tree of words broad if it contains $\epsilon$, is prefix closed, and at each retained word $w$ contains $wR_i$ for every $i$ and $wH_{i,n}$ for all but finitely many $n$ **for each** $i$. The exceptions can depend on $w,i$. Finite intersections are broad. Every retained word has a broad tree of continuations.

Identify profiles agreeing in value at every node of some broad tree. This is an equivalence relation. If $p,p'$ agree on such a tree, then $[p_w]=[p'_w]$ for each retained $w$, by the continuation property. In particular $R_i$ descends to a map on classes. A single $H_{i,n}$ need not descend. For fixed $i$, the resulting sequences of classes for two representatives agree eventually. All shifts below use raw representatives.

Take a singleton for $e$, fixed by all letters. For $\tau=\sigma_1\cdots\sigma_k t$ take $A_\tau=\prod_l D_{\sigma_l}$ using the already constructed domains, with the empty product a singleton. Put $D_\tau$ equal to the set of classes of raw profiles for $A_\tau$. This is induction on type complexity. Write $E([p])=p(\epsilon)$ for current extension. At $t$, truth means membership of the empty tuple. Every subset of an argument domain is available as a current extension by a constant profile.

## 2. Interpretation of C

Here is a direct interpretation of terms. It avoids treating an individual entrance as a map on classes. For a finite raw environment $g$ representing the free parameters, write $[g_w]$ for the tuple of classes after shifting each representative by $w$. For **any** set-valued function $f$ of the classes of those parameters, with values in $\mathcal P(A)$, the function

$$w\longmapsto f([g_w])$$

is a raw profile. Indeed at every residual take a common cutoff for the finitely many raw parameters there. The return and higher-index equations hold componentwise as exact raw identities. All three laws thus persist after every further suffix. Changing representatives preserves the resulting class by the finite intersection and continuation facts. This observation does not require any uniform bound on the quantified domain.

For each term $M$ of relational type take a raw denotation $P_M(g)$, with the class as its denotation. Variables use their given representatives. Constants for the Boolean operations, quantifiers and identity have constant profiles with the ordinary truth tables on the current domains. In particular the universal quantifier at $\sigma$ has extension $\{Y\in D_{\sigma t}:E(Y)=D_\sigma\}$. Identity has the diagonal of the domain as extension. Leibniz identity gives the same test since all subsets occur as current extensions. Signature constants can be uniform, with the unique individual for individual names and top for relational names.

Recursively define application and abstraction by their extensions at each word. Write $\llbracket M\rrbracket_a$ for the denotation at a class assignment $a$.

$$
\begin{aligned}
P_{MN}(g)(w)
 &=\{\bar z:(\llbracket N\rrbracket_{[g_w]},\bar z)
                  \in E(\llbracket M\rrbracket_{[g_w]})\},\\
P_{\lambda x.M}(g)(w)
 &=\{(a,\bar z):\bar z\in E(\llbracket M\rrbracket_{[g_w][x:=a]})\}.
\end{aligned}
$$

The body is evaluated for all $a$ in the whole indicated domain. The observation above applies at each inductive step. In particular changed outer representatives agree at each retained node for **all** $a$ simultaneously. We never intersect a family of trees indexed by bound arguments.

For these coherent representatives, $P_M(g)_w=P_M(g_w)$ as raw profiles, by concatenation, including for variables. Substitution follows by induction, using this identity for the substituted term under a binder, with the usual renaming to avoid capture. Applying an abstract to $N$ gives the body's extension at every $w$ with $x$ assigned $\llbracket N\rrbracket_{[g_w]}$, proving β. Abstracting $Mx$ in a fresh $x$ gives the extension of $M$ at every $w$, proving η. For an arbitrary relational variable $p$ this uses $E([p_w])=p(w)$.

Thus application, abstraction, identity, classical truth conditions and quantifiers validate H. If H proves a biconditional, the two sides agree at every class assignment. In particular they agree at each shifted environment with each tuple of newly bound arguments. Their abstracts have identical profiles. This validates Logical Equivalence with its theoremhood condition, and hence C. This argument uses the [relational type system of the map](https://github.com/zwlgzwlg/Logical-Maps/blob/4e4bc21071de81bdce7f3315aaf9bc6f732c35db/logical-maps/topics/classicism/background/framework.md).

Since $\Box p$ is $p=\top$, necessity means truth on a broad tree. In particular for chosen raw representatives, writing $\bar a_w$ for componentwise residuals,

$$
\begin{aligned}
\Box X[\bar a] &\iff [\bar a_w]\in X(w)\text{ on some broad tree},\\
F\le X &\iff F(w)\subseteq X(w)\text{ on some broad tree}.
\end{aligned}
$$

In the second line the universal quantifier ranges over the whole tuple domain at each word. Every closed sentence with these signature interpretations has a constant profile. Hence each true closed sentence is necessary.

## 3. Finiteness

As in the [map’s arithmetic definitions](https://github.com/zwlgzwlg/Logical-Maps/blob/4e4bc21071de81bdce7f3315aaf9bc6f732c35db/logical-maps/topics/classicism/background/arithmetic.md), a relation is finite if some finite Frege cardinality holds of it. In this structure this is equivalent to ordinary finiteness of its current extension. Indeed, by induction the $k$th numeral holds exactly of relations with $k$ current tuples. Zero tests emptiness and successor removes one member. Every numeral belongs to every inductive property, and the set of denotations of the standard numerals is itself the current extension of a property by a constant profile. Thus these exhaust the finite cardinalities at the evaluation point. This also covers the empty tuple.

## 4. The diagonal choice

Fix a raw $F$ with $E=F(\epsilon)$ infinite. Choose $j$ strictly above a cutoff of $F$. Hence $F_{H_{j,n}}=F$ for all $n$. We need $b_n\in E$ such that for every fixed raw argument tuple $a$,

$$
[a_{H_{j,n}}]\ne b_n\qquad\text{for all but finitely many }n. \tag{*}
$$

Let $r$ be the well-defined return $R_j$ on tuple classes. If $r[E]$ is infinite, choose $b_n$ with pairwise distinct returns. A hit implies $[a]=r(b_n)$, so occurs at most once. Otherwise some fiber in $E$ is infinite. Fix a raw tuple $u$ representing its common return. At each $n$ choose $b_n$ in that fiber different from $[u_{H_{j,n}}]$. A hit requires $[a]=[u]$, and then the two entrance sequences agree eventually. This proves $(*)$.

## 5. A tester that survives all returns

Define $X$ by a deterministic stack, initially at a base with cutoff $j$ and full output $A_\tau$. There is also an absorbing state with full output. Each live frame remembers its predecessor and has its own cutoff. At a live state of cutoff $c$ do the following.

- Every letter of index greater than $c$ leaves the state alone.
- $H_{i,n}$ with $i\le c$ pushes a frame of cutoff $i$. Its output is full, with one exception. When pushing directly from the base at $i=j$, its output is $A_\tau\setminus\{b_n\}$.
- $R_i$ with $i\le c$ pops a frame of matching cutoff. If there is no such top frame, including at the base, go to the absorbing state.

The output after a word is $X(w)$. This is a raw profile. A matching push and return undo each other, or both letters stutter if above the cutoff. After any entrance of index $i$ every larger index stutters, also when that entrance itself stuttered. Every reachable state has a finite cutoff or is absorbing.

Fix any raw tuple $a$. Build a broad tree starting at the base. At each retained base node $w$, omit only the children $wH_{j,n}$ where $[(a_w)_{H_{j,n}}]=b_n$. This is a finite deletion by $(*)$ applied to the **current** raw tuple $a_w$. Elsewhere retain every child.

Every retained node passes the test. To see this, keep the tuple present just after each push with the corresponding frame. While that frame is exposed, larger indices fix that tuple exactly by law 3. Nested pushes followed by matching returns restore it exactly by law 2. A mismatched effective return goes to the absorbing state. Equivalently, induct on path length with the invariant that each stored tuple is fixed above its frame cutoff, passes the output there, and returns under its matching letter to the stored tuple of the preceding frame. At the base allow the tuple to change under higher letters, updating it before the next push. Thus whenever a frame with an omission is exposed, its tuple is the same as at its original allowed push.

It follows that $\Box X[a]$ for **every** current tuple $a$, even outside $E$. Yet at every one-letter word $H_{j,n}$,

$$
 b_n\in F(H_{j,n})=E,\qquad b_n\notin X(H_{j,n}).
$$

No broad tree can avoid this entire row. Therefore $F\not\le X$. This contradicts weak inextensibility of $F$, which would give $F\le X$ whenever every current member necessarily passes $X$. By Section 3, Finite Weak Inextensibility holds at every tuple of types.

## 6. Failure of Finitude and Actuality

For each $j$ take the same stack with propositional output, true at the base and everywhere except that a direct push from the base at $j$ has false output for every $n$. These are distinct propositions. For $j<k$ the $j$-stack remains true on the whole $k$-row at the base, while the $k$-stack is false there. Thus $D_t$ is infinite and its universal property is not finite by Section 3.

Given any true proposition $p$, take $j$ above its cutoff. The $j$-stack is true but $p$ does not entail it, as the entire $j$-row shows. So Actuality fails directly.

The distinction between the two quantifier orders is essential. Each old tuple passes on its own broad tree. Testing a universal closure asks for **one** broad tree on which all tuples pass. For instance the number predicate at an infinite type has a tester omitting a different numeral on each entrance. Every fixed numeral survives the pruning. No single broad tree saves them all. This is why admitting a property of the standard numerals at the evaluation point does not give the Barcan step.

**Scope.** This is a direct model of C by term interpretation in ZFC. The individual entrance letters on raw representatives are not asserted to be arrows of an action model on quotient domains.

## Lean replay

The standalone package in `topics/classicism/verification/priority-profiles/` checks the direct semantics above with Lean 4.33.1 and its standard library. Run `python3 check.py` there. The theorem `Priority.certificate` covers all finite argument tuples, including the empty tuple, and refutes Finitude at unary type $t$. It also refutes Actuality. The files prove the rules of H and replacement under binders directly for context maps. They do not translate the map's syntax or supply a generated action-model certificate.

The Lean diagonal chooses $b_n$ outside the finitely many images at $H_{j,n}$ of fixed representatives of the returns of earlier choices. If a fixed tuple is ever hit, it represents the return of that choice. Eventual agreement then prevents any sufficiently late hit.

## Further verdicts

These arguments are ordinary mathematics. The splitting lemma is also checked in Lean as `Priority.atomless`.

### Closed sentences and infinity

Interpret individual names by the sole individual and relational names by top. All constants are uniform. A closed term has no parameters to shift, so its coherent profile is constant. Since the signature contains a relational name, that name agrees with the closed pure top of its type. This refutes [[independence-signature-r]] at arity zero. Both [[no-contingency-signature-r]] and [[no-pure-contingency-r]] hold. In particular, each true universally closed instance below is necessary.

Write $L_j$ for the stack proposition with initial cutoff $j$, true while live and permanently false after an unmatched effective return. It is true initially, false after $R_j$, and unchanged by $R_k$ for $k>j$. Thus the $L_j$ are pairwise distinct. This proves [[infinity-t]], and the finiteness lemma gives [[necessary-axiom-of-infinity-t]]. Write $d_k$ for the $k$th numeral at $t$, of type $\nu_t=(tt)t$. The $d_k$ are distinct since every finite set of propositions is the extension of a property.

The two-individual instance refutes [[infinity-e]]. The second successor of zero at $e$ belongs to $\mathbb N_e$ by induction, but the closed sentence saying it holds of some property is false and hence impossible. This refutes [[potential-infinity-e]].

### No atoms at any relational type

Let $F\ne\bot$ at any relational type. Choose $j<k$ above its root cutoff. Use a stack of cutoff $k$ with two absorbing states. An unmatched effective return goes to the true absorbing state if it is $R_j$ at the base, and to the false one otherwise. Give live states false output. This defines a proposition $M$. The change only distinguishes destinations of unmatched returns, so matching returns still undo pushes and both absorbing states satisfy all three raw laws.

Restrict $F$ pointwise to $M$ and to $\neg M$. The first restriction has residual $F$ after $R_j$, and the second has residual $F$ after $R_k$. Neither can equal bottom, since a broad tree witnessing emptiness would witness emptiness of $F$ on the corresponding continuation tree. They are disjoint and below $F$, so both are strictly smaller.

This gives [[necessary-atomlessness]] at $t$. At every relational type there are also no self-atoms. A self-atom would have to be an atom whenever instantiated on some broad tree. No residual can be an atom by the same argument, so its extension would be empty throughout that tree, contrary to being nonbottom. Hence [[necessary-atoms-are-strong-atoms-r]] and [[necessary-self-atoms-are-strong-atoms-r]] hold vacuously.

### Choice

For each type, including $e$, take a set-theoretic well-order of its domain and use its reflexive graph as a constant profile. Every nonempty current extension has a least element under it, at every word. This proves [[modal-well-ordering-r]].

For [[modalized-relational-choice-r]], at each word keep the least output of each nonempty fiber of a given relation. This fixed function of the extension preserves all raw identities and cutoffs. On a broad tree witnessing necessary seriality the result is everywhere total and functional, and it is included in the original relation everywhere.

Functional Choice ([[functional-choice-r]]) fails at input type $\nu_t$ and output type $t$. Take a constant relation whose current graph sends $d_k$ to $L_k$ for each $k$ and all other inputs to $\top$. A selecting operation $X$ would satisfy $X d_k=L_k$. Choose $k$ above the cutoff of a representative of $X$. Then $R_k$ fixes both $X$ and the closed numeral $d_k$, so it fixes their application. Yet it changes the truth value of $L_k$. Equality of classes is preserved by this mandatory return, a contradiction.

### A countable family without a join

For $C\subseteq\mathbb N$ let $P_C$ use the stack of cutoff zero, true exactly when its stack consists of one frame pushed from the base with label $n\in C$. Partition $\mathbb N$ into infinite sets $B_k$. The $P_{B_k}$ are pairwise distinct on the first row of entrances of index zero. Their set is a current property, countable relative to $t$ by the constant relation pairing $P_{B_k}$ with $d_k$.

Given any upper bound $z$, choose a representative. For each $k$ it is true at $H_{0,n}$ for all but finitely many $n\in B_k$. Pick one such $n_k$ and let $D=\{n_k:k\in\mathbb N\}$. Then $z\land\neg P_D$ is strictly below $z$ because the infinitely many selected entrances cannot all be pruned. It still bounds each $P_{B_k}$. For fixed $k$, prune $H_{0,n_k}$ at every node and intersect with a broad tree witnessing $P_{B_k}\le z$. On the resulting tree $P_{B_k}$ and $P_D$ cannot both be true. Thus [[countable-boolean-completeness-t]] fails.

### Returns and modal principles

The proposition $M$ above has a necessary true residual after $R_j$ and a necessary false one after $R_k$. Hence $\Diamond\Box M$ and $\neg\Box\Diamond M$, refuting [[modal-dot-two]]. For any true $p$, choose $j$ above its cutoff. Then $L_j$ is true, but $p\le\Diamond L_j$ fails at $R_j$. This refutes [[vicinity]].

Let $a$ be true exactly when the word contains an even number of letters of index zero. Higher letters do nothing and each effective push and matching return toggle twice, so this is a raw profile. At every word $a$ differs from its value after a further $R_0$. Thus $\Box\Diamond a$ and $\neg\Diamond\Box a$, refuting [[mckinsey]].

At every residual where $a$ is true, take a fresh $q=L_0$. It is true there. After $R_0$ we have $\neg a$, and after a second $R_0$ we have $a\land\neg\Diamond q$. Both returns are mandatory. Thus no word satisfies

$$
a\land\forall q\, .\,q\to\Box(\neg a\to\Box(a\to\Diamond q)).
$$

This refutes [[irrecoverability]] since $a$ is true at the root.

### Two-hat necessity

Put $\Box_{\ne}p=\exists v\, .\,v\land\Box(\Diamond v\to p)$ and $\Diamond_{\ne}q=\neg\Box_{\ne}\neg q$. To prove $\hat{\hat\Box}p$ for a true $p$, we need a true $q$ such that $\Box(\Diamond_{\ne}q\to p)$.

Use a stack with initial cutoff equal to a root cutoff of $p$, with $q$ true exactly at its live base. Each time the base is exposed, the entire residual of $p$ is its original profile. Indeed, above-cutoff letters fix it at the base. On a push, store the preceding profile. Larger indices fix the profile after that push by law 3, and a matching return restores the stored profile by law 2. The same argument applies inductively to nested frames. A mismatched effective return ends the live run.

At any word where $p$ is false, the stack of $q$ is therefore dead or nonempty. If dead, $q$ is permanently false, so $\Box_{\ne}\neg q$ holds with $v=\top$. Otherwise let $i$ be the top priority and take a fresh $v=L_i$. Its empty stack has the same cutoff as the exposed frame. Until $v$ dies, its frames exactly track the new frames above that old frame, since the two stacks always enable the same letters. Popping the old frame requires a return unmatched for $v$. A mismatched effective return above it also kills $v$. Thus whenever $q$ reaches its base, $v$ is permanently false. This proves $\Box(\Diamond v\to\neg q)$ there, with $v$ initially true. Hence $\Diamond_{\ne}q$ fails at every word where $p$ is false, proving [[necessary-truth-implies-two-hat-necessity]].

Finally, the parity proposition $a$ is true and therefore two-hat necessary. For every true $v$, at every first $H_{0,n}$ we have $\Diamond v$ by the mandatory return $R_0$, yet $a$ is false. No broad tree can witness $\Box(\Diamond v\to a)$. Thus $\Box_{\ne}a$ fails, refuting [[two-hat-implies-nd-necessity]].

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.3, the definition of C
