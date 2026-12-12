# M4 report: finite weak rigidity, atoms and Boolean Completeness

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.

## Answers

| Question | Answer |
| --- | --- |
| □Finite Weak Rigidity ∧ Self-Atomicity (type t) ⇒ Boolean Completeness | **unresolved** |
| Finite Weak Rigidity ∧ □Strong Atomicity (type t) ⇒ Boolean Completeness | **unresolved** |

The strongest combination, □FWR ∧ □Strong Atomicity (t) ⇒ BC, is open as well, and so
is the weakest, FWR ∧ Atomicity (t) ⇒ BC. Neither a countermodel nor a proof came out
of this session. Following Cian's hunch, I looked for countermodels first. What follows is
what I recorded, why the obvious constructions fail, and what a countermodel would need.

## What I recorded

- `groups/expansions-of-pure-reducts.yaml`: one new shared argument,
  `reduct-finite-weak-rigidity`, gated to sources `absorbing-entrance-hyperfinite-group` and
  `iterated-ultrafilter-fronts`, with `fails: [finite-weak-rigidity-r]`. FWR is a pure schema.
  The map already derives its failure at both sources. The expansion keeps the complete pure
  theory, so the failure carries over. The two variants
  `independent-numeral-predicates-source-absorbing-entrance-hyperfinite-group` and
  `independent-numeral-predicates-source-iterated-ultrafilter-fronts` were the only candidates
  the engine listed for the two questions, both with FWR unknown. Both now fail FWR, FWI, □FWR
  and □FWI. They were never real candidates: their verdict was unknown only because the group
  transfers pure verdicts source by source and FWR had not been transferred.
- Engine check: no new model conflicts. The only verdicts that changed are those four failures
  in those two variants. `validate` is OK.
- Open questions under `--background none` (two premises): 57,833 before and 57,833 after
  (Core: 471 open). The new verdicts settle nothing new, because other models already witness
  every separation they give. Their value is that the two questions now have no spurious
  candidates.

## Survey of recorded models

- Every proved model with Self-Atomicity (t) (or □Strong Atomicity (t)) and without BC fails
  FWR and □FWR. That covers the finite-support models, coalesced sums, entrance models,
  free-word models, iterated fronts and Stone models: 52 with SA(t) and 27 with □StA(t).
- Every proved model of FWR either has BC, or fails SA(t), □StA(t) and Atomicity (t). The
  models with BC are the full finite models, the symmetry-constrained ones and the
  ultraproducts of finite models. The reduced-power family has FWR or □FWR but fails all three
  atom principles (`reduced-power-retraction` and its relatives; `reduced-power-stack` has FWR
  but not □FWR). Ultraproducts of finite full models cannot separate the two: BC, SA and FWR
  are first-order schemata true in every finite full model, so Łoś preserves all three.

## Two lemmas (C only; proofs short, not recorded)

1. **GLBs reduce to joins of self-atoms.** Assume SA(t). For X of type tt, let A(X) be the
   self-atoms below every member of X. Then y is a GLB of X iff y is an LUB of A(X).
   Every lower bound z of X satisfies z ≤ y for any upper bound y of A(X). If not, z∧¬y is
   possible, and a self-atom below it lies in A(X) but not below y. So BC at t, under SA(t),
   amounts to: every property of self-atoms has a join. Necessary Actuality follows from
   SA(t). Using it, the natural candidate at a world v, "some self-atom true here is below
   every X-member", reduces to "every X-member is true here". This is the candidate GLB
   ∀x(Xx→x), and it works exactly when X can be replaced by a coextensive weakly rigid
   relation. That case is the recorded result WRC ⇒ BC; FWR rules it out for infinite X.

2. **The collapse obstruction.** Let c be a self-atom and B_c := λp. p ≤ c (persistent by 4).
   At a continuation where c is true, c is the true atom, so the members of B_c there are
   ⊥ and c. At a continuation where c is impossible, the only member is ⊥. Both are
   transports of current members. So B_c fails weak inextensibility only at a continuation
   where c is **possible but false** and a proposition below c appears there that is not the
   transport of a current one. Under FWR, every self-atom with infinitely many propositions
   below it needs such "deferral" continuations. Also, two self-atoms that are true at the
   same continuation are identified there, since both are its true atom. So transports cannot
   tell self-atoms apart at continuations where they hold. Any memory of which self-atom was
   which must live at continuations where they are possible but false.

## Constructions tried, and why they fail

1. **Root with germs and terminal sites.** The root's propositions are 2 × P(ℕ)/Fin and its
   free-ultrafilter entrances lead to one-world sites. SA(t) holds: every (0,[U]) is a
   self-atom. BC(t) fails. But terminal sites have only ⊤ and ⊥, so λp.⊤ is weakly rigid
   (BF at t), and FWR fails. Making the sites ultraproducts of finite full models, so that
   their own FWR holds by Łoś, gives the same failure if root germs are arbitrary sequences:
   every internal site entity is then a transport. Restricting germs to G_i-invariant elements
   (symmetric style) does not help either. The property "invariant at site i" is itself
   invariant, so it gives an infinite weakly rigid root property.
2. **Finite-support forecasts.** The root's current extensions are free. Its forecasts to
   copies n ∈ ℕ of a fixed model K are finitely supported, i.e. constant off a finite set.
   Root propositions are then 2 × (finite-or-cofinite K-valued). They are atomic, with strong
   atoms "this is copy n", and BC(t) fails through the even copies. But the property
   {w_n : n ∈ ℕ} of these world-propositions is weakly rigid: its transports lie in {⊤, ⊥}.
   This is lemma 2 in action, and FWR fails.
3. **Adding atoms to `reduced-power-retraction`.** I only analysed this; nothing is recorded,
   and M1's records are untouched. That model gets FWR from its return coordinates. A site
   entity (S, x) remembers the root entity x, so transport is injective, and the diagonal
   tester argument extends every infinite family. Self-atoms are incompatible with this
   memory. A self-atom c true at a site must arrive as the site atom (1, ⊥), with empty
   return coordinate, but injectivity needs the return coordinate to be c. And with the
   diagonal return, every root proposition recurs at later sites, so none of the germ
   propositions (0,[U]) can be a self-atom. Changing the entrance so that c arrives as
   (1, ⊥) where it holds and as (0, c) where it does not ("deferred") is not a Boolean
   homomorphism: h_i(c∨d) would have to be (1, d), not (1, ⊥), at an index in U_c \ U_d. The
   attempt also forces (0,[ℕ]) to be a self-atom, which kills every deferral.

## What a countermodel needs, and what I would try next

Lemma 2 says a countermodel needs continuations where root self-atoms are possible but false,
remembered injectively, and with fresh propositions below them. Lemma 1 says BC(t) can only
fail through a family of self-atoms with no join. That points to a **well-founded ranked**
version of the reduced-power construction. Each stage carries a rank. A root of rank α has
free-ultrafilter entrances to sites whose return coordinates go to stages of lower rank. A
self-atom is a proposition that becomes true at exactly one rank, as the "this site" atom
there. Before that rank it is carried injectively in return coordinates as a deferred
proposition, so each proposition can hold at most once along a branch. The ranks can follow
the well-founded fronts of `iterated-ultrafilter-fronts` (which has SA and □StA but fails FWR,
through its Tame Rigidity argument). The reduced-power diagonal tester would then have to be
run at every rank. For the second question only the root needs FWR, but strong atoms must
appear at every stage, so new strong atoms have to appear at later stages (lemma 2 again,
applied to λw.□(w=⊥ ∨ Atom w)).

On the proof side, by lemma 1 the target is: under FWR, every property of self-atoms has a
join. A proof would have to turn an infinite joinless family of self-atoms into an infinite
weakly rigid relation. Lemma 2 shows where it would have to use FWR: at the deferral
continuations, to rule out fresh propositions below a self-atom. I see no way to do that
without a rigidity principle stronger than FWR, which is some evidence for Cian's hunch.

## Records found wrong

None. One remark: the expansion group (`groups/expansions-of-pure-reducts.yaml`) transfers
source verdicts by hand, one argument per source, so many pure verdicts of its members are
missing (for example SA(t) and □StA(t) for the iterated-fronts variant). A single argument
that inherits every pure verdict of the source would remove a whole class of spurious open
questions and candidates. That is an engine or group-design change, so I did not make it.
