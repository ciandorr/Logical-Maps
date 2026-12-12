# Integration audit, 12 December 2026

Branch `cloud/integrate-2026-12-12`, from `20c4c087` (the local session's merge of the seven
overnight Lean branches L1–L7). Claude Opus 5.5 (Anthropic), prompted by Cian Dorr.

## 1. The merge builds

`lake exe cache get`, then `lake build Classicism` on `20c4c087`, from a fresh checkout with
only Mathlib's cache: **2485 jobs, no errors**, at default parallelism on 4 CPUs.

- Time: **2088 s (35 min)**.
- Peak memory: **13.5 GB** used on the machine (`free`, sampled every 5 s). No module was killed,
  so `LEAN_NUM_THREADS` was not lowered.

**Merge fixes: none were needed** beyond the two the local session made before `20c4c087`. Those
were one copy of `MonoidModel.infinitelyManyIndividuals` (L6/L7) and one `meets` entry per
condition on the nine `finite-support-*` records. Two further checks found nothing:

- No duplicate declaration, missing import or renamed namespace surfaced in the build.
- No YAML mapping in the topic, `lean:` blocks included, has a duplicate key. The check read
  every record with a loader that reports repeated keys, since PyYAML silently keeps the last one.

## 2. Checks on the merge (commit `68cd6083`)

- `pmap.py lean classicism`: the generated `Statements.lean`, `ModelStatements.lean` and
  `MapDerived.lean` were already up to date.
- `pmap.py lean-check classicism --update`: **OK** (pending proofs remain), no `ERROR` lines. It
  rewrote only `map/index.json` and changed no record status.
- `pmap.py validate classicism`: OK (177 principles, 728 results, 683 models).
- `pmap.py selftest`: OK.
- `scripts/check_public.py`: PASS.
- Statement coverage: all **972** `/-- \`id\`` headers of `Statements.lean` at `63d93d0f` are
  still generated (1468 now).

## 3. L3's small full models wired to L2's and L6's conditions

### New Lean

| file | contents |
| --- | --- |
| `Models/SmallFull/Table.lean` (appended) | The frame conditions on a composition table, decidable: `Table.SeesA`, `Directed`, `Undirected`, `Comparable`, `Incomparable`, `DeadEnd`, and the combinators `Everywhere`/`Somewhere` (at every / some object reachable from `b`). The transfer lemmas to the frame of the table's category are `VTable.sees_iff`, `directedAt`, `undirectedAt`, `comparableAt`, `incomparableAt`, `deadEndAt`, `everywhere` and `somewhere`. The file now imports `Classicism.Semantics.Frames`. |
| `Models/SmallFull/FrameMeets.lean` (new) | The models' proofs (below), plus five general lemmas. `directedAt_of_comparable`: comparable implies directed. `maximalPartialOrderAt_of_wf`: a partial order with `>` well-founded. `infinitely_many_everywhere_of`: infinitely many arrows out of every reachable object give infinitely many propositions everywhere in a full model. `natModel_infinitely_many_individuals_everywhere`. `ACBC.lastHom`: the last letter of a word as a hom to `(Function.End (Fin 3))ᵐᵒᵖ`, which the relation `ac = bc` preserves. |
| `Models/SmallFull.lean` | One import line, and one line in its docstring. |

Each finite instance is closed by one kernel `decide` on the table (no `native_decide`). The
infinite models use L2's lemmas (`directedAt_of_top`, `deadEndAt_of_top`,
`comparableAt_of_linear`, `deadEndAt_of`), L6's `InfinitelyManyPropositions.everywhere`, or a
case analysis of the arrows. As in L3, every theorem about arrows is stated for any action `D`,
so one theorem serves the record and its `individuals-fixed-infinite` variant.

L6's lemmas for full models are applied to the model's existing `full-model` proof:

- `Premodel.Full.codomainIntensions` gives `codomain-intensions`;
- `Premodel.Full.rigidHaecceityDisjunctions` gives `rigid-haecceity-disjunctions`;
- `Premodel.ExtFull.finiteExtensionPropertiesEverywhere (Full.extFull _ …)` gives
  `finite-extension-properties-everywhere`.

All 13 records claim these three, through the group `full-action-models`.

### Conditions now proved, per model

Every one of the 13 records, and each of the nine `individuals-fixed-infinite` variants, also
gets `codomain-intensions`, `rigid-haecceity-disjunctions` and
`finite-extension-properties-everywhere`. The variants also get
`infinitely-many-individuals-everywhere`. The frame conditions are below. "(+ev)" adds the
`-everywhere` form; "(+sw)" adds the `-somewhere` form.

| model | frame conditions proved |
| --- | --- |
| `full-three-object-fork` | comparable, directed, dead end (+ev), undirected somewhere (at `V`: `g₁`, `g₂`), incomparable somewhere |
| `full-diamond` | directed (+ev), dead end (+ev), incomparable (+sw) (`h₁`, `h₂`) |
| `full-folded-involution` | comparable (+ev), directed (+ev), dead end (`f`, since `k ∘ f = f`) |
| `full-involution-with-exit` | comparable (+ev), directed (+ev), dead end (+ev) |
| `full-two-object-retract-at-w1` | comparable (+ev), directed (+ev) |
| `full-two-object-chain-new-individual` | comparable (+ev), directed (+ev), dead end (+ev) |
| `full-two-object-chain-free-loop` | comparable (+ev), directed (+ev), dead end, maximal partial order |
| `full-free-loop-with-exit` | comparable (+ev), directed (+ev), dead end (+ev) |
| `countably-many-sections` | comparable (+ev), directed (+ev) |
| `full-monoid-ac-equals-bc` | undirected (`a`, `b`: `m a ≠ m' b` by the last letter); `infinitely-many-propositions-everywhere` |
| `full-infinite-s5` | `infinitely-many-propositions-everywhere` |
| `full-omega-chain-new-individuals` | comparable (+ev), directed (+ev); `infinitely-many-propositions-everywhere` |
| `countable-terminal-fan-new-individual` | dead end (+ev), maximal partial order (+ev), undirected (two terminals) |

With these, every condition that has a Lean predicate and that a record (directly, through the
group, or through a parameter value) says the 13 models and their `individuals-fixed-infinite`
variants meet now has a proof in their `lean.meets`. The one exception is `sigma-top`, which the
relative model supplies. The new entries are under the comment
`# integration 12 December 2026` in each record's `lean:` block.

### Verdicts added

`MapDerived.lean` gains **431 certificates**: 114 on the 13 records and 317 on their generated
variants (Σ variants and `individuals-fixed-infinite` variants). They come from 16 arguments:

- the frame arguments of L2: `directed-(necessary-)dot-two`, `undirected-(necessary-)dot-two`,
  `comparable-(necessary-)dot-three`, `incomparable-(necessary-)dot-three`,
  `dead-end-(necessary-)mckinsey` and `maximal-partial-order-(necessary-)grz`;
- the arguments of L6: `necessary-relational-choice-codomain-intensions`,
  `intensional-choice-well-ordering`, `rigid-power-tight` and
  `necessary-axiom-of-infinity-propositions`.

| model | new on the record | on its variants |
| --- | --- | --- |
| `full-three-object-fork` | .2, .3, McKinsey, □McKinsey hold; □.2, □.3 fail; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 32 |
| `full-diamond` | .2, □.2, McKinsey, □McKinsey hold; .3, □.3 fail; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 32 |
| `full-folded-involution` | .2, □.2, .3, □.3, McKinsey hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 29 |
| `full-involution-with-exit` | .2, □.2, .3, □.3, McKinsey, □McKinsey hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 32 |
| `full-two-object-retract-at-w1` | .2, □.2, .3, □.3 hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 26 |
| `full-two-object-chain-new-individual` | .2, □.2, .3, □.3, McKinsey, □McKinsey hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 10 |
| `full-two-object-chain-free-loop` | .2, □.2, .3, □.3, McKinsey, Grz hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 32 |
| `full-free-loop-with-exit` | .2, □.2, .3, □.3, McKinsey, □McKinsey hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 32 |
| `countably-many-sections` | .2, □.2, .3, □.3 hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 24 |
| `full-monoid-ac-equals-bc` | .2 fails; □Axiom of Infinity (`t`), Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 33 |
| `full-infinite-s5` | □Axiom of Infinity (`t`), Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 17 |
| `full-omega-chain-new-individuals` | .2, □.2, .3, □.3, □Axiom of Infinity (`t`) hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 9 |
| `countable-terminal-fan-new-individual` | .2 fails; Grz, □Grz, McKinsey, □McKinsey hold; Rigid Power, □Rigid Power, □Intensional Choice, □Transversal Choice hold | 9 |

All of these agree with the records: `validate` passes, and every verdict comes from a recorded
argument whose conditions the record claims. Some verdicts that the conditions would also give,
such as □Relational Choice, are not counted here, because they were already certified by another
route. The engine keeps the first.

## 4. Skipped, and why

- **Conditions in L3's table that still have no Lean predicate**:
  - counting: `boundedly-many-propositions`, `boundedly-many-individuals`,
    `finitely-many-arrows-everywhere`, `countably-many-arrows`,
    `finitely-many-individuals-everywhere`/`-somewhere`, `finitely-many-propositions-somewhere`,
    `infinitely-many-propositions-eventually-everywhere`;
  - the `*-free-arrows` family: `comparable-free-arrows`(`-everywhere`),
    `incomparable-free-arrows`, `uniquely-factored-free-arrows-everywhere`,
    `free-nonepic-composite`;
  - the arrow conditions `irreversible-arrow`, `fixed-arrow`, `nonidentity-isomorphism`,
    `trivial-isomorphisms-everywhere`, `trivial-left-stabilisers-everywhere`,
    `retracted-arrows-invertible-everywhere`, `noninvertible-retracted-arrow`,
    `relationally-epic-arrows`, `numbered-returning-arrows`;
  - also `independent-pair`, `actuality-contingent`, `arbitrary-infinite-set`,
    `homogeneous-individuals`, `sigma-apart` and `individuals-apart`.

  Giving them predicates was outside this task. Most are short on the tables once they have
  them.
- **`sigma-top`**: supplied by the topic's relative model for `sigma: top`, as before.
- **The choiceless variants** (`…-metatheory-*`) get nothing, by the map's rule. Their missing
  `meets` are expected.
- **`full-retraction-independent-constants`** still has no Lean model (see `L3_REPORT.md`), so its
  `comparable-arrows`(`-everywhere`) and `directed-arrows`(`-everywhere`) are not wired.

## 5. lean-check summary lines

| | base `63d93d0f` | merge (`68cd6083`) | now |
| --- | --- | --- | --- |
| generated statements | 972 | 1411/1411 (1468 headers) | 1411/1411 (1468 headers) |
| verified proofs | 632 | 687 | 687 |
| model verdicts | 880 in 101 models, 800 from arguments | 2297 in 150 models, 2214 from arguments | **2728** in 150 models, **2645** from arguments |
| argument verdicts | 61 in 50 arguments | 105 in 91 arguments | 105 in 91 arguments |

Now, verbatim:

```
  principle definitions: 177/177
  generated statements: 1411/1411
  verified proofs: 687/1411
  variants: 78/103 stated, 72 verified
  model verdicts: 2728 stated, 2728 verified, in 150 models; 2645 of them from arguments
  argument verdicts: 105 stated, 105 verified, in 91 arguments
  updated Lean certificates after successful audit
classicism: OK (pending proofs remain)
```

Other checks after the wiring:

- `pmap.py validate classicism`: OK.
- `pmap.py selftest`: OK.
- `scripts/check_public.py`: PASS.
- `Statements.lean` is unchanged by the wiring, and all 972 base headers are still generated.
- No `sorry` and no new axiom. Every certificate is audited by lean-check against `propext`,
  `Classical.choice` and `Quot.sound`, and no helper theorem is in `Classicism.Map.Arguments`.

## 6. Build time and memory

| run | time | peak memory used (machine, 5 s samples) |
| --- | --- | --- |
| `lake build Classicism`, full, on the merge | 2088 s | 13.5 GB |
| `lean-check --update` on the merge (library already built) | 33 s | — |
| `lean-check --update` after the wiring (rebuilding `SmallFull`, `ModelStatements` and what depends on them) | 169 s | 2.7 GB |

The new modules elaborate in a few seconds, the table `decide`s included.
