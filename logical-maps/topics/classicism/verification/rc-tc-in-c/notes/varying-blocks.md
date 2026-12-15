# Separate restrictions need not have a common refinement

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This addresses the comparison proposed in §7 of [universal-forest](universal-forest.md). The example is a model of C with both RC and TC. The construction is external in ZFC. It uses a countable elementary substructure and the regular open algebra of Cohen forcing. It needs neither a transitive model of ZFC nor an assumption of consistency stronger than the ambient metatheory.

## 1. Comparison problem and answer

For a relation $r$ and a proposition $p$, let $r_p(b,a)$ mean $p\land r(b,a)$. Denote by $x\equiv_p y$ the bisimilarity of §2 of [universal-forest](universal-forest.md) for $r_p$. In particular, it is persistent, and a comparison pairs off all current predecessors by this same comparison when $p$ is true. This formulation is a formula of C. Write $x\sim y$ for $\exists p(p\land x\equiv_p y)$.

There is a single strict relation $r$ with two components, each an actual well-order with a greatest element, such that at the evaluation point:

* All comparisons of $r$ persist, and all labels have $A_r$. The predecessor sets are linearly ordered. The two orders are isomorphic, and there is even a relation which is an isomorphism at every point.
* The two tops have the same predecessors up to $\sim$, in both directions. The same true restriction can be used for any prescribed finite collection of pairs.
* The two tops are not $\sim$-equivalent. Indeed, no true restriction makes all paired predecessors equivalent under that restriction.

Thus extensionality by actual predecessor classes fails for this proposed relation. The failure occurs with very simple order types. It does not follow from the modal accessibility of the labels that all individual agreements can be imposed together.

## 2. How the worlds move

There are two copies of the order
$$
 L=B_0+B_1+B_2+\cdots+\{\infty\},\qquad B_i=\{i\}\times\omega
$$
with the ordinary order within each block. Individuals are the elements of $\{0,1\}\times L$, and $r$ orders each copy separately, with no cross edges. A state has a binary real $d$ attached. The arrows out of it are the finite sets $J$ of coordinates with $d_i=0$. The target is obtained by setting all these coordinates to $1$, and composition is union. The empty set is the identity. Starting with any designated state, use just the states accessible from it. All labels in copy 0 are fixed by the arrows. In copy 1 an arrow $J$ adds one to the second coordinate of every label of $B_i$ for $i\in J$, leaving all other labels fixed, including the top. No block can be changed twice. These functions are strictly increasing on the components and obey composition.

The construction below gives a coherent order parameter with the indicated extension at all states. It also gives the coherent relation matching identical positions of the two copies. This second relation need not send a pair of matching **transported** labels to true at the target.

The crucial property of the domains is the following.

> Whenever $p$ is true at a state, there is a coordinate $i$ with $d_i=0$ such that $p$ is still true at the one-coordinate arrow $\{i\}$. The coordinate can be taken above any prescribed natural number.

Each finite set of coordinates, on the other hand, has a true proposition saying that none of them have changed since the starting point. We now give domains checking both assertions and closure of the model.

## 3. A supply of codes before taking the countable substructure

Let $\mathbb B$ be the complete Boolean algebra of regular open subsets of $2^\omega$. A finite flip of bits at $J$ induces an involutive Boolean automorphism $h_J$. Write $z_J$ for the clopen condition that the bits of $J$ are all zero. At a state allowing $J$, the change of state is this flip. We first define ground sets of codes $C_\alpha$, operations $T_J$ for **every** finite set $J$, and equality values $[a=b]_\alpha\in\mathbb B$. The action equations for $T_J$ are only needed for disjoint successive $J$.

For $e$ take the individual domain in §2, equality values zero or one by ordinary equality, and $T_J$ the maps just given. Attach pin $\{i\}$ to a moving-copy label in $B_i$, empty pin otherwise.

For a relational type $\alpha=(\beta_1,\ldots,\beta_k)t$ with $k\ge 0$, a code $a$ consists of a finite pin $F$ and functions
$$
 a_H:\prod_j C_{\beta_j}\longrightarrow\mathbb B\qquad (H\subseteq F).
$$
Require these functions to respect the equality values in the sense
$$
 \bigwedge_j [b_j=c_j]_{\beta_j}\ \le\
       (a_H(\bar b)\leftrightarrow a_H(\bar c)).
 \tag{3}
$$
Here and below equivalence with arguments in $\mathbb B$ denotes the Boolean biconditional. For $k=0$ the functions are just values in $\mathbb B$. The pin of $T_Ja$ is again $F$, with
$$
 (T_Ja)_H=a_{H\cup(J\cap F)}.
$$
Write $\mathrm{app}(a,\bar b)=a_\varnothing(\bar b)$. Define
$$
 [a=c]_\alpha=
 \bigwedge_{J\text{ finite}}\left(
 z_J\ \Rightarrow\
 h_J\left(\bigwedge_{\bar b}
 \big(\mathrm{app}(T_Ja,\bar b)\leftrightarrow
      \mathrm{app}(T_Jc,\bar b)\big)\right)\right).
 \tag{4}
$$
Each inner meet ranges over the full ground product of lower code sets. The construction is inductive on type, with the argument types strictly smaller. The equality values are equivalence relations in Boolean logic, by pointwise equivalence and meets. For $J=\varnothing$, (4) implies that application respects equality in its first argument, so together with (3) it respects equality in all arguments.

We use two elementary facts. First $T_KT_J=T_{J\cup K}$ for disjoint $J,K$, and $T_Ja=T_{J\cap F}a$ for a pin $F$ of $a$. Second,
$$
 z_J\wedge[a=c]_\alpha\le h_J([T_Ja=T_Jc]_\alpha).
 \tag{5}
$$
For $e$ the second fact holds by equality preservation. For (4), on $z_J$ any further allowed $K$ is disjoint from $J$ and the corresponding conjunct reduces to the one for $J\cup K$. In particular equality is preserved along the allowed changes.

## 4. Actual states and actual intensions

Choose a countable elementary substructure $M$ of $H_\theta$ with the preceding data, where $\theta$ is regular and sufficiently large for these sets, their operations, and the finite constructions below. Such a $\theta$ exists since we use only countably many finite types. Include the individual orders, the coordinates and all needed fixed parameters. Write $B=\mathbb B\cap M$. Choose an ultrafilter $u$ of $B$ meeting $D\cap M$ for every dense subset $D$ of $\mathbb B^+$ in $M$. This is possible by enumerating the countably many requirements and choosing successively stronger nonzero conditions in $M$.

The following truth rule will be used repeatedly. If $(b_i)_{i\in I}$ is a family in $M$ with join $b$ in $\mathbb B$, then
$$
 b\in u\quad\Longleftrightarrow\quad
 b_i\in u\text{ for some }i\in I\cap M.
$$
Indeed the conditions below $\neg b$ or below one of the $b_i$ are dense. Elementarity finds an index in $M$ in the latter case. By complementation there is a corresponding meet rule. Each finite flip of $u$ has the same genericity since the automorphism belongs to $M$. In particular for each $b\in u$ there is a finite cylinder $[s]\in u$ with $[s]\le b$, by the dense basis of cylinders.

Let $d_i$ record which value of bit $i$ is in $u$. The real $d$ has infinitely many zeros by genericity. Start at $u$ and take the arrows of §2, with target ultrafilter $u^J=\{b:h_J(b)\in u\}$. The resulting states have distinct reals, and we use the same symbols at each state, with $u$ now its local ultrafilter.

At this state take all codes in $C_\alpha\cap M$ modulo the equivalence $[a=c]_\alpha\in u$. The individuals are exactly those of §2, since the ground set is countable in $M$. Transport is given by $T_J$, well defined by (5), and actual application is given by $\mathrm{app}(a,\bar b)\in u$. A code thereby gives a profile by applying its transports at all target arguments. By (4) and the meet rule that profile determines the equivalence class of the code exactly. All finite sets of coordinates occur in $M$, and the tuples of codes tested in each target are precisely the tuples from the corresponding product in $M$. Thus after identifying codes with profiles this is an action premodel, including at the nullary type. In particular identity of predicates has its required modal reading.

For a true proposition with code $a$ and pin $F$, choose a cylinder $[s]\in u$ below $a_\varnothing$. A zero coordinate $i$ beyond the finite sets $F,\mathrm{dom}(s)$ can be changed and $[s]$ remains true in the target ultrafilter. The transported proposition still uses $a_\varnothing$. This proves the crucial property. For a guard excluding changes on $F$ use the code with pin $F$, value $1$ for $H=\varnothing$ and $0$ otherwise. This is where it matters that the domains admit only codes in $M$, rather than arbitrary profiles defined once the particular real $d$ is given.

## 5. Comprehension including higher types

Here are details to ensure that the quantifiers and the restrictions on the profiles are compatible.

Work in the ground sets before passing to $M$. Every elementary formula formed from the application and equality tests of the code structure, Boolean connectives and quantifiers has a Boolean value. Use meets and joins over the code sets for its quantifiers. They are available in $\mathbb B$. The value respects equality of all free arguments in the sense of (3), by induction using (3), (4) and Boolean distributivity of meet with an element over arbitrary joins. When the formula and parameters are in $M$, membership of the value in any of the selected ultrafilters gives ordinary satisfaction at the corresponding object. The quantifier step uses exactly the rule of §4, so it ranges over the admitted equivalence classes. This argument is about an elementary language with sorts of codes and actual application, before introducing arbitrary typed abstractions.

For a formula $\phi(\bar x,\bar b)$ with parameters among the codes, define a predicate profile with pin $F$ the union of the pins of $\bar b$. Its $H$-table at input $\bar a$ is
$$
    [\,\phi(\bar a,T_H\bar b)\,].
 \tag{6}
$$
This satisfies (3) and is a code. It belongs to $M$ for parameters there by elementarity. Its extension at an arrow $J$ gives exactly $\phi$ evaluated at the target on its current input and on the transported parameters, since $T_{J\cap F}\bar b=T_J\bar b$. The construction works with zero input variables too.

For clarity, the elementary language suffices here by a recursive translation of typed terms. An individual variable denotes its assigned code. To evaluate a fully applied predicate variable use its application test. For a partial application, or an abstraction having a relational result, the table of its extension on **all remaining inputs** is given by the fully applied expression. At a logical constant these tables use the indicated Boolean values and quantifiers. A predicate term as a parameter of another term can be replaced by its table code. More explicitly one may run the following induction for each term $t(\bar b)$.

* Produce a code-valued function $c_t(\bar b)$ which has pin contained in the union of the input pins, respects Boolean equality of inputs and commutes with allowed transport up to Boolean equality, meaning
$$
 z_J\le h_J([T_Jc_t(\bar b)=c_t(T_J\bar b)]).
$$
Variables satisfy this directly. For logical constants the ground table is the Boolean interpretation on the current inputs, with empty pin. Equality is (4), and universal quantification is the meet of current applications at the quantified sort. The functions respect equality by the preceding calculation.
* For application $t=AB$ use as current table the application of $c_A(\bar b)$ to $c_B(\bar b)$ followed by all the remaining arguments. For abstraction $t=\lambda x.R$ use as current table the application of $c_R(\bar b,x)$ to the remaining arguments after $x$. A body of type $t$ uses its nullary table. The type system allows no functional type returning an individual. The current tables respect Boolean equality in all inputs by induction.
* Given such a current table $V(\bar b,\bar a)$, use (6) with $V$ in place of the bracketed formula. This respects Boolean equality of the parameters as **profile codes** by (4), (5) and the respect of the current table. In detail, at any allowed $J$ the transported table on arbitrary target arguments is $V(T_J\bar b,\bar a)$, so equality of input parameters implies equality of all these tables. Commutation with transport follows on each further allowed $K$ by $T_K T_J=T_{J\cup K}$. The pin and the table index in the two syntactic codes need not literally coincide.

The operations for each finite typed expression are ground set constructions and hence available in $M$. The term clauses at each selected state now follow by induction using the actual tests of §4 and the meet and join rules. The usual profile interpretation of every term is admitted. This verifies the closure condition for an action model of C, including substitutions of higher-order parameters.

## 6. Both choice principles hold

At any sort $\alpha$ choose an external well-order of its ground code set which belongs to $M$, by elementarity. Denote the strict ground order by $\prec$. Define the Boolean values
$$
 b(c,x)=[c=x]\land\neg\bigvee_{d\prec c}[d=x].
$$
These respect equality in $x$. Use the empty-pin predicate table
$$
 R(x,y)=\bigvee_{c\prec d}\big(b(c,x)\land b(d,y)\big).
$$
It satisfies (3) and belongs to $M$. At each selected state the relation orders the objects by the $\prec$-least representative of their equivalence class among the codes in $M$. Indeed all joins displayed have the truth rule of §4. The restriction of $\prec$ to the actual set of codes in $M$ is externally well-ordered, so this is a well-order even externally. This construction works independently at every sort. Taking minima in fibres or equivalence classes by comprehension gives RC and TC, respectively.

## 7. The two orders and the comparison

The order $r$, its two fields, and the matching of like positions in the two copies are all empty-pin codes with constant Boolean entries given by their described tables on the individual sort. Their transports have exactly these same tables. The top labels are fixed. For the following verification one can work directly with the resulting action model. No genericity is used except for the crucial property of §2.

**Accessibility.** In the fixed copy use external induction on position, simultaneously at all states, and modal progressivity of $A_r$. For the moving copy induct first on block number, simultaneously at all states. In a given block prove accessibility for all positions at states with bit $1$ by ordinary external induction on the position. This block is then frozen forever. Next, for states with bit $0$ induct on position again. At an arrow on which the bit stays $0$, all predecessors in the same block are strictly earlier positions. At an arrow on which the bit changes to $1$, the result for the entire frozen block applies, even to a new predecessor of the transported label. Earlier blocks have already been handled. Modal progressivity gives each step. Finally the tops are accessible because every possible predecessor is a block label.

**Necessary alignment on true restrictions.** At any state where $p$ holds, $x\equiv_p y$ entails that the two ordinal positions agree. By the matching test each predecessor on either side is paired with a predecessor on the other side, and here all the ordinal edges are available. External induction on the position of $x$ proves the claim for all $y$ simultaneously. The two sets of earlier positions must agree. This calculation applies again at every later state where the transported $p$ is true.

**Individual comparisons.** For corresponding labels in $B_n$, let $p$ be the guard excluding any changes of bits $0,\ldots,n$. For the test relation $Z$ in §2 of [universal-forest](universal-forest.md) use the formula that if $p$ is true then the arguments are in blocks through $n$ at the same position. The block and position tests use the constant tables. In the cone of the original state, once $p$ is false it stays false. At a point where it is true, equally positioned labels through block $n$ remain equally positioned at every further $p$-point. Each predecessor at a $p$-point has a counterpart at the same position, which therefore satisfies the required boxed $Z$. At other points there are no $r_p$-edges. This proves the boxed test and the desired comparison. The same $p$ works on the whole indicated prefix, in particular on any finite list of matched non-top pairs by choosing $n$ large enough.

**No common comparison.** Suppose the tops are $\equiv_p$ for a true $p$. By §2 change a single zero bit $i$ while preserving $p$. At the original point the matching test for the tops pairs the very first moving label of $B_i$ with a fixed label of $B_i$ in position zero, by necessary alignment. The comparison of that pair persists. After the change, the moving label occupies position one and its partner position zero. This contradicts necessary alignment at the target. The same argument shows there is no true $p$ for which all corresponding non-top pairs are $\equiv_p$.

This verifies each claim of §1. In particular, equality of the current sets of predecessor classes can fail to be equality of the two roots under **every** common true restriction, even with persistent orders having all the accessibility properties used for the forest. The obstruction is not just lack of an assignment of restrictions. The bit-prefix guards themselves can be given as an actual family of propositions by a represented graph: choose the code for each prefix and take the table on a block label and proposition code equal to the Boolean equality of that proposition with the indicated prefix code. This table respects (3) since individuals have crisp equality. It need not be the graph of a term whose outputs have the same interpretation at every future occurrence.

## Scope and verification

The example uses the ideally pinned idea of the Logical Maps model background with a restriction on the ground tables coming from a Boolean algebra. The relevant background is the [definition of action models](https://github.com/zwlgzwlg/Logical-Maps/blob/main/logical-maps/topics/classicism/background/models.md). The modal matching and progressivity lemmas were already checked in [Bisim.lean](../lean/Bisim.lean) and [FutureRec.lean](../lean/FutureRec.lean). The Boolean algebra construction, genericity, and order computation here are external mathematical proofs. Neither a countermodel to the choice implication nor a proof of it is claimed.
