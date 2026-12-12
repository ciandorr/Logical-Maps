# A2 report: □Atomlessness with □Finite Weak Rigidity, and the FWI conjecture

Claude Fable 5.2 (Anthropic), prompted by Cian Dorr, 12 December 2026. Branch
`cloud/a2-atomless-finite-weak-rigidity`.

**Finite Weak Inextensibility ⇒ Finitude is not settled.** I found neither a model nor a proof.
Nothing recorded here bears on it or on Relational Choice ⇒ Transversal Choice.

## Summary

| Question | Answer | Where |
| --- | --- | --- |
| Is □Atomlessness compatible with □Finite Weak Rigidity? | **Yes, and the map already has the model**: `reduced-power-stack-with-cantor-loops` | existing record; nothing new needed |
| Finite Rigidity at the source of `symmetric-cohen-classes-with-new-numbers` | **Fails** (M6 expected it to hold) | new argument `class-bit-orbit` in that model, new section of its write-up |
| A Boolean-valued (forcing) reduced-power stack | Not built: the Cohen-style version would fail Finite Rigidity for the same reason as the source; the Cantor-loops stack is the version that works | this report |
| FWI ⇒ Actuality | **Unresolved** | this report, "What I learned" |

Open questions with up to two premises under `--background none`: 50969 before and 50969 after.
The new verdict settles none of them: the model already failed Finite Inextensibility and □Finite
Rigidity, so it separates nothing new. Its value is the corrected expectation and the lesson in
section 2.

## 1. □Atomlessness and □Finite Weak Rigidity: already witnessed

The conjectured record `necessary-atomlessness-with-necessary-finite-weak-rigidity` (M6, today) asks
for a model of □Atomlessness and □Finite Weak Rigidity. The proved model
`reduced-power-stack-with-cantor-loops` (Opus 5.5, also today) is one. The engine gives it
□Atomlessness, □Finite Weak Rigidity, □Finite Rigidity and □Finite Inextensibility, and it is the
only model on the map with the first two. Its write-up proves Atomlessness in the section
"Propositions" (a possible proposition is cut down to a smaller clopen set of loops), and every
closed sentence is top or bottom there, so the boxed forms follow. There Actuality and Finite Weak
Inextensibility both fail, the latter by $\lambda p\,.\,w$ with $w$ "no entrance or return has been
taken".

I did not edit M6's conjectured record (it is not mine to change). Its question is settled by the
existing model; the note in it that "every proved model with □Atomlessness fails □Finite Rigidity"
was true when written and is no longer. Someone with authority over that record could turn it into
a pointer.

That model is the "Boolean-valued stack" of the task brief in the form that works: the algebra is
the clopen algebra of the Cantor group, and the entities are locally constant functions of the loop.
Section 2 says why the Cohen-algebra form M6 proposed does not.

## 2. Finite Rigidity fails at the source of the generic labelled classes

Recorded as argument `class-bit-orbit` of `models/symmetric-cohen-classes-with-new-numbers.yaml`
(`fails: [finite-rigidity-r]`), with the proof in a new last section of the write-up of the same id.
The engine now also derives the failure of Finite Weak Rigidity there, in both variants (one
individual; the labels as individuals). No other model's verdicts changed and there are no
conflicts.

In brief. Let $b_l$ be the Boolean value of "the real of the class of label $l$ has first bit one",
$u_l$ the source proposition $(b_l,[\text{constant }b_l])$, and $F$ the source property of
propositions that is crisply true of exactly the $u_l$, with germ the constant sequence of the
auxiliary property "is some $b_l$". $F$ has empty support, infinitely many instances, and is
persistent. A source tester has a germ $(w_n)$ with **one finite support $S$ for the whole
sequence**. Necessity at the sink loops forces $w_n(b_l)=1$ for $V$-most $n$, for each $l$; the
support makes the set of such $n$ the same for all $l\notin S$; so on one set in $V$ the tester is
$1$ at every $b_l$, and it cannot leave out a diagonal class $[b_{l(n)}]_V$. At the sink the testers
are arbitrary classes, but there the instances are all the diagonal classes and the same conclusion
follows directly. So $F$ is rigid and infinite.

M6's argument `sink-finite-rigidity` left the source open because the invariant entities it used
can be left out one coordinate at a time: a sequence of invariant entities has empty support. An
orbit of a non-invariant entity cannot.

The lesson for constructions: a loop group gives rigid infinite relations whenever some entity has
an infinite orbit and forecasts must be uniformly supported. A forcing-valued stack with finite
permutations of labels as loops and supported forecasts would have exactly these orbits, so it
would fail Finite Rigidity. In the Cantor-loops stack every entity is locally constant on a compact
group, so every orbit is finite; that is why it works.

The sibling `symmetric-cohen-classes-disagreeing-arithmetic` already fails Finite Rigidity on the
map; I did not examine it.

## 3. FWI ⇒ Actuality: what I learned (unresolved)

Nothing below is recorded in the map; none of it is a proof.

**(a) Where the limit ultrafilter must sit.** By the limit lemma of the conjecture's write-up, if
Actuality fails there is an ultrafilter $\mathcal W$ on the other worlds along which truth at the
point is the limit. Two additions:

- If $x\ne y$ at the point, then $x$ and $y$ stay distinct at $\mathcal W$-most worlds. In any
  structure with returns that merge entities ($jx=jy$ for some $x\ne y$), $\mathcal W$ therefore
  sits on worlds reached without a return. In a stack these are the pure entrances.
- Let $S$ be the set of worlds at which every tester of $\lambda x^\sigma.\top$ taken from the
  point still holds of everything. FWI says no truth is included in $S$, so $\mathcal W$ can be
  chosen with $S\notin\mathcal W$: at $\mathcal W$-most worlds some tester fails, while each single
  tester fails only on a $\mathcal W$-null set. Loops, being bijections, lie in $S$; this is the
  general form of the "loops-only guard".

**(b) What this suggests for the stack.** In the stack the root and every entrance world see each
other ($jh_n=1$), so they see the same worlds and differ only in which is actual. The shape
compatible with (a) is a *coupled* stack: no free layer-0 extension; the actual extension of an
entity is the limit of its forecast along a fixed free ultrafilter $V$ on the indices, at every
layer and every node; identity and necessity remain "for almost all sequences" (modulo finite
sets). Then:

- Actuality would fail: a proposition true at the root is true at $V$-most entrances, so nothing
  like $\alpha$ or $w$ exists.
- The diagonal testers would survive, and inside every truth. Given a truth $p$, true at the
  entrances in some $P\in V$, and an infinite $F$ with members $e_k$, take an infinite $A\subseteq
  P$ with $A\notin V$ and let the tester omit $h_ne_{k(n)}$ at the indices $n\in A$ only. Its
  actual extension is still everything (the limit along $V$ ignores $A$), each $e$ is omitted at
  finitely many indices, and $F\le X$ fails at infinitely many entrances inside $p$.
- $\Box p$ is constant on the cluster of the root, so it satisfies the coupling; the objection in
  item 6 of the write-up (no returns) does not arise.

**(c) The one obstacle, stated exactly.** Coupling must hold for the proposition every formula
denotes, so the root must satisfy Łoś's theorem along $V$: $\varphi(\bar a)$ at the root iff
$\varphi(h_n\bar a)$ at $V$-most entrances. For $\forall$ and $\exists$ this fails for arbitrary
forecasts: an entity whose forecast at $n$ is $\{b_n\}$ with $b_n$ outside the range of $h_n$ has
empty actual extension and is instantiated at every entrance. (This is item 5 of the write-up; my
contribution is only that it is the *sole* obstacle I can find once the worlds are seen to form one
cluster.) So the domains must be cut down to forecasts that are blind to new elements at $V$-most
indices while still able to omit them on $V$-null infinite sets, and the cut must be closed under
definability. I tried: dropping the memory layers so that witnesses at the entrances glue (then
$h_n$ is not injective, $x=y$ can be false at the root and true at $V$-most entrances, and the
coupling fails for identity; the memory layers are what make $h_n$ injective, and they are what
blocks gluing); tame families in which agreement on an infinite set implies agreement
almost everywhere (germs of functions definable in an o-minimal structure: Łoś holds, but then a
definable set of indices is finite or cofinite, and no tester can fail on a $V$-null infinite set);
and letting the return from entrance $n$ forget part of the root entity (not made precise). The
lemma that would settle it positively:

> There are domains $K_\tau$ of stacks of coupled forecasts, closed under application and
> abstraction, such that (i) for every family $(b_n)_{n\in P}$, $P\in V$, of entities definable at
> the entrances from images of root parameters there is a root entity $y$ with $h_ny=b_n$ for
> $V$-most $n$, and (ii) for every infinite set of root entities $e_k$ and every infinite $A$ there
> is an infinite $A'\subseteq A$, $A'\notin V$, such that the forecast omitting $h_ne_{k(n)}$ at
> $n\in A'$ is in the domain.

(i) and (ii) pull against each other exactly as "closure under limits" and "thin domains" do in the
write-up's summary, but (i) asks for closure only along $V$ and (ii) for thinness only off $V$,
which is not obviously contradictory.

**(d) Towards a proof instead.** The natural candidates for a weakly inextensible infinite
relation without Actuality all need an infinitary meet (of the truths $\forall x\,.\,Xx$ over the
testers $X$) or a choice of testers by an entity; the closed sentence
$\forall X\,.\,(\forall p\,.\,\Box Xp)\to\forall p\,.\,Xp$ does not help because a transported
tester need not be a tester at the new world. I found no argument.

## Anything wrong in the records

- Nothing mathematically wrong found. The `notes` of
  `necessary-atomlessness-with-necessary-finite-weak-rigidity` are out of date (see section 1).

## What I would try next

1. The lemma in 3(c): look for a cut of the stack's domains by a *partial* gluing condition,
   perhaps with the return from entrance $n$ remembering the root entity only up to an equivalence
   that gets finer with $n$, so that $V$-families of entrance entities with different memories
   still have a common root entity.
2. A general argument for the map: "a group of loops with an infinite orbit and uniformly supported
   entrance coordinates refutes Finite Rigidity", with a condition in `conditions.yaml`, if a
   second model needs it.

## Counts

`python3 scripts/pmap.py lynchpins classicism --background none`: 147 classes, 683 fitting models,
50969 open questions with up to two premises (1058531 of 1109500 settled), before and after.
`validate classicism` is OK; the engine reports no model conflicts; the only verdicts that changed
are the two variants of `symmetric-cohen-classes-with-new-numbers` (Finite Rigidity and Finite Weak
Rigidity now fail).
