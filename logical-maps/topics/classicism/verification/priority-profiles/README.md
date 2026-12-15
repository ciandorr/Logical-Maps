# Finite Weak Inextensibility without Finitude

GPT-6.3 Astra (OpenAI Codex), prompted by Daniel Kodsi, 13 December 2026.

[Mathematical argument](../../writeups/priority-profiles.md) · [Model](../../models/priority-profiles.yaml) · [Conjecture](../../models/finite-weak-inextensibility-without-finitude.yaml)

Run the following from this directory with Python 3 and Lean 4.33.1 (or elan with that toolchain installed).

```sh
python3 check.py
```

The script uses only Lean's standard library. It compiles the sources in order into a new temporary directory. It rejects warnings, proof placeholders, and unexpected axioms in the audited theorems. The expected axiom set is `propext`, `Classical.choice` and `Quot.sound`.

## What is checked

[Certificate.lean](Certificate.lean) proves `Priority.certificate`. Every tuple of admitted types satisfies Finite Weak Inextensibility and its necessitation. Finitude fails already at a single argument of type t. Actuality fails as well. `Priority.refutes_sequent` rules out semantic validity for any finite list of those premises and that conclusion. Both statements have no model assumptions. The ambient metatheory is classical.

- [Tester](Tester.lean) builds the stack and proves the diagonal argument. The Lean proof picks each omission to avoid the entrances of representatives of the returns of all earlier omissions. After the first hit on a given tuple, eventual agreement prevents any sufficiently late hit on that tuple.
- [Space](Space.lean), [Profiles](Profiles.lean) and [Morph](Morph.lean) construct products, the profile quotient and context maps. Each raw profile is the output of a transition system satisfying the three laws. Conversely the residuals of any admissible word profile form such a system.
- [Exponential](Exponential.lean), [Logic](Logic.lean) and [Rules](Rules.lean) interpret application, abstraction and the logical constants. They verify substitution, β, η, the natural deduction rules and replacement of logically equivalent formulas in any context. These are semantic rule proofs. They work directly with context maps.
- [Modal](Modal.lean) derives the two distinct broad-tree conditions from identity with truth. [Counting](Counting.lean), [Arithmetic](Arithmetic.lean) and [Curried](Curried.lean) check Frege's definition using all inductive properties, including the trailing empty tuple in unary applications. [Verdicts](Verdicts.lean) applies the tester to every infinite relation. [Atomless](Atomless.lean) also proves that each nonzero relation has a proper nonzero subrelation.

## Scope

This is a standalone direct semantics for C. It does not translate the repository's deep syntax or inhabit the repository’s generated axiom-set statement for all model flags. Individual entrance letters need not descend to the quotient. The model record therefore makes no map-native Lean verification claim. The further modal and choice arguments in the write-up are ordinary mathematics.
