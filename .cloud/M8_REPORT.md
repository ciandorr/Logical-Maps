# M8 report: core questions on the finite-rigidity family

Agent M8 (Claude Opus 5.5, prompted by Cian Dorr), 12 December 2026. Branch
`cloud/m8-finite-rigidity-core`. Two new model records, each with a write-up; no existing record
was edited.

## Answers

| Question | Answer | Where |
| --- | --- | --- |
| □Finite Rigidity ⇒ Finite Weak Rigidity | **Refuted** (even □Finite Inextensibility ⇏ FWR) | `models/index-symmetric-stack-base.yaml`, `writeups/index-symmetric-stack-base.md` |
| Finite Weak Rigidity ⇒ Relational Choice | **Refuted** (even □FWR ∧ □FI ⇏ RC) | `models/baire-property-reduced-power-stack.yaml`, `writeups/baire-property-reduced-power-stack.md` |
| □Finite Inextensibility ⇒ Transversal Choice | **Refuted** (same model) | same |
| □Countable Boolean Completeness ∧ □FR ⇒ Finitude | Unresolved | notes below |
| Inextensible Comprehension ∧ □FR ⇒ Finitude | Unresolved | notes below |

### 1. FWR ⇒ RC and □FI ⇒ TC: the reduced-power stack without a Vitali set

Cian's hint works directly. The [[reduced-power-stack]] (Fable 5.2, 11 Dec) uses no ultrafilters:
forecasts are taken modulo "almost all sequences" (broad trees), and entrances and application are
defined on equivalence classes without choosing representatives. Its proofs of Finite
Inextensibility and Finite Weak Rigidity use only countable choice (a sequence of distinct members
of an infinite extension, and one element per index), so the whole stack, with all its verdicts
except the two choice ones, is available in ZF + DC. Work in ZF + DC + "every set of reals has the
Baire property" (consistent relative to ZF, Shelah 1984). Layer-0 extensions are arbitrary sets, so:
embed $2^\omega$ into the propositions ($a\mapsto$ the proposition with truth value $a(m)$ in layer
$m$ and empty forecasts), take the uniform property $A_C$ for each $E_0$-class $C$, and let $U(A,p)$
hold iff $A$'s extension is not a coded $E_0$-class or $p$ belongs to it. $U$ is serial, and a
functional subrelation would yield an $E_0$-transversal (Vitali-type set), which cannot have the
Baire property. So Relational Choice fails, hence Transversal Choice, Well-Ordering, Zorn, etc.
Recorded verdicts: the stack's verdicts (re-argued for ZF + DC) plus `fails relational-choice-r`.
Intensional Choice is left open there.

### 2. □FR ⇒ FWR: an index-symmetric base under the stack

New construction. Let the finitary permutations Π of ℕ act on entrance indices, and so on the
stack's entities. At the evaluation point (and the stages reached from it by returns) the domains
consist of the *symmetric* entities (forecasts with exactly Π-equivariant representatives); at a
stage of depth d ≥ 1 (d more entrances than returns) the top d layers are arbitrary and the rest is a
symmetric entity. Π is an automorphism of the whole structure, so the denotations of terms with
symmetric parameters are symmetric, and it is a model of C.

Key lemma: a Π-invariant set of index sequences containing a broad tree contains all sequences
without repeats. Hence at the base, "for almost all s" on symmetric data means "at every injective
s", and symmetric testers cannot run the stack's diagonal argument (omitting the k(n)th member at
entrance n). Consequences at the base:
- Weak Rigid Comprehension (the relation whose forecasts are exactly the images of a set S is
  weakly rigid); so with infinitely many propositions, **FWR fails**; also Boolean Completeness
  (derived; also direct), Atomicity at t (propositions = a power-set algebra), Transversal Choice.
- Every entrance leads to a stage with all the stack's testers, where every inextensible and every
  weakly rigid relation is finite. An inextensible base relation is then finite via its images at
  depth 1 and the stack's case-1 tester (which is admissible: it differs from top only in a symmetric
  layer). So **□FI, hence □FR, holds**.
- □CBC fails (depth-1 stages).

Engine: no conflicts. From these verdicts it derives, among others, that Actuality, Boolean
Completeness, Countable Boolean Completeness and the Necessity of Arithmetic hold at the evaluation
point, and that Barcan, Tame Rigidity, Weakly Rigid Power, Atoms are Strong/Self Atoms, Inextensible
Comprehension and Vanishing Actuality fail there.

### 3–4. The two Finitude questions (unresolved)

- *□CBC ∧ □FR ⇒ Finitude.* Every known □FR model (the stack and the two above) gets Finite Rigidity
  at entered stages from forecasts modulo the Fréchet-type ideal of broad trees, and that ideal is
  exactly what makes Countable Boolean Completeness fail at t (a countable family of forecasts with
  no least upper bound). Replacing it with a countably complete ideal (e.g. co-countable on ω₁)
  makes countable weakly persistent sets have weakly inextensible hulls, i.e. infinite countable
  rigid relations, killing FR. The index-symmetric trick restores completeness only at base stages,
  and the entered stages must still diagonalize. A model would need a new mechanism for refuting
  rigidity of countable relations that does not rely on a non-σ-complete ideal; I would next try
  to prove the implication at least for propositions (FR at type (t)t against CBC at t).
- *Inextensible Comprehension ∧ □FR ⇒ Finitude.* With Finite Inextensibility, IC gives Finitude, so
  a countermodel needs infinite inextensible (non-persistent) relations but no infinite rigid ones,
  at every accessible stage. In stack-like models a return restores the actual extension, and the
  stack's case-1 tester then refutes inextensibility of any infinite relation; with Vanishing
  Actuality (which gives IC) Finite Rigidity yields Finitude by the recorded result. A model would
  need actual extensions that are not restored by returns while some actual-world proposition is
  not vanishing. I did not find one.

## Open questions settled

`python3 scripts/pmap.py lynchpins classicism --background none`: open questions with up to two
premises went from **57,833** (branch start) to **56,387** (final), so **1,446 settled**. The first two
models settled 1,412, and Transversal Choice at the index-symmetric base settled 34 more. The two
recorded conjectures that were off limits (FWI ⊬ Finitude, RC ⊢ TC) are still open: neither new model
has FWI, and the stack without a Vitali set fails both RC and TC, while the symmetric base has both.

## Problems found in existing records

None found. (A minor observation: the `reduced-power-stack` argument `choice-layer-by-layer` is the
only place where its verdicts need more than dependent choice.)

## Next steps

- Check whether the index-symmetric base also satisfies Strong Actuality, Intensional Choice, and
  which signature principles; its closed sentences can be contingent (CBC is true at the base and
  false at depth 1), so No Contingency fails there.
- The same symmetric-base trick may give models of other "base-only" completeness principles over
  stack-like models, e.g. BC ∧ □FI ∧ ¬Finitude (already given here) and possibly variants with many
  individuals.
