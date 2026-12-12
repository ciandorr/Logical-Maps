# M5 report: Countable Boolean Completeness in full Boolean-valued models

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026.

## Answer

**Actuality ∧ □ND ⇏ □Countable Boolean Completeness (type t): refuted** by
`full-boolean-valued-atom-and-atomless`, `full-boolean-valued-atom-and-cohen-real` and their variants
built in L (4 models). This is the outcome you and Cian expected.

Countable Boolean Completeness (type t) and its □ form, member by member (all universes):

| member | CBC(t) | □CBC(t) | reason |
| --- | --- | --- | --- |
| atom-and-atomless (Bacon) | holds (already derived) | **fails** (new) | A adds a Cohen real |
| atom-and-cohen-real | holds (already derived) | **fails** (new) | A adds a Cohen real |
| collapse-without-new-reals | holds | holds (already recorded) | countably closed |
| cohen-with-fixed-analysis | holds | holds (already recorded) | countably closed |

## What I recorded

All of it is in the group `groups/full-boolean-valued.yaml` (appended), plus a write-up:

- New group condition `adds-no-countable-sequences`: A is (ω,∞)-distributive.
- Group argument `necessary-countable-boolean-completeness-t-new-real` (requires `adds-a-real`):
  fails `necessary-countable-boolean-completeness-t`.
- Group argument `necessary-countable-boolean-completeness-no-new-sequences` (requires
  `adds-no-countable-sequences`): holds `necessary-countable-boolean-completeness-r`, at every
  relational type.
- `meets: adds-no-countable-sequences` appended to `boolean-valued-collapse-without-new-reals` and
  `boolean-valued-cohen-with-fixed-analysis`. Their verdicts were already recorded by their own
  (sketchier) `countable-bounds` arguments. The new group argument gives a full proof and a general
  criterion. I did not remove their own arguments.
- Write-up `writeups/countable-completeness-in-full-boolean-valued-models.md`, which contains the full
  proofs of both criteria.

## Proofs in brief

Setup: `≤` is crisp, and N_σ is crisply the set of numerals; at t these are pairwise distinct.

**Failure when A adds a real.** Take c_n and d₀≠0 such that no nonzero d ≤ d₀ decides every c_n, and
take disjoint nonzero a_n. Let X send (0,a_n) to (0,c_n). Then Ctbl_{t,t}(X) has value ⊤, through the
crisp injection into the numerals. Suppose d ≤ d₀ is nonzero and lies below the value of LUB(p,X).
Comparing p with p ∧ ¬(0,a_m) shows that d decides every c_n, which is impossible. So the instance's
A-coordinate misses d₀, and its box fails.

In forcing terms: in V[G] with a new real r, {a_n : n ∈ r} has no supremum in Ǎ.

**Holding when A is (ω,∞)-distributive.** Below the value that R injects X into the numerals, the
elements X(y) ∧ R(y,k̄) form one partition for each k. Take a common refinement d′ of these
partitions. It picks a countable ground set Y₀, and d′ forces that the pointwise sup of Y₀ is the LUB.

## What it settles

Under `--background none`, open questions with at most two premises fell from **57,833 to 57,347:
486 settled**. The engine shows:

- no model conflicts;
- the only verdict changes are the 4 new □CBC(t) failures;
- `validate` is OK.

## Other principles

The task also named `finitude-r`, the finite-rigidity family, McKinsey/.2/.3/Grz/Irrecoverability
and Vanishing Actuality. In every group member these were already decided, so there was nothing to
record.

The only unknowns left in the members depend on the ambient universe:

- `necessity-of-analysis` in the ZFC versions of atom-and-atomless and atom-and-cohen-real;
- `necessity-of-second-order-analysis` in the ZFC version of atom-and-cohen-real;
- CH contingency and the second-order analysis principles in
  `boolean-valued-collapse-without-new-reals-universe-zfc`.

For example, under large cardinals Cohen forcing preserves projective truth, while over L it does
not. So ZFC proves neither verdict, and these are not really open questions about the models.

## For other owners (not my files)

`expansions-of-pure-reducts`, member `independent-numeral-predicates`, variants
`-source-boolean-valued-collapse-without-new-reals` and
`-source-full-boolean-valued-atom-and-cohen-real-universe-constructible`:

- In both, □CBC(t) (and in the first, □CBC(r)) is still unknown, along with the infinity family.
- These models keep the complete pure theory of their source's designated point. Each instance of
  □CBC(t), and the negation of the failing instance, is a pure closed sentence.
- So □CBC(r) and □CBC(t) should hold in the collapse variant, and □CBC(t) should fail in the
  Cohen/L variant (the failing instance is at σ = t).
- Someone who knows how that group transfers pure verdicts should check whether the instances do
  transfer this way, since the variant uses a compactness model, and add the verdicts if so.

I found nothing wrong in the existing records. One small point: in `full-boolean-valued-atom-and-atomless`
and `-cohen-real`, the arguments that record `fails: necessary-countable-boolean-completeness-r` were
already about the type-t instance. They could have recorded the stronger t failure, and the new group
argument now does so.

## Next

There is a gap between the two criteria: an algebra that adds no reals but does add a new countable
sequence of ordinals (Namba forcing under CH). Does Ǎ stay countably complete there? The failure proof
needs a ground antichain indexed by the ground set that the new countable set is a subset of. No
member uses such an algebra. If one is wanted, a member built on Namba forcing over a CH ground would
test it.
