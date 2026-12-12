# M1 report: unknown verdicts of the reduced-power models

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026. Branch
`cloud/m1-reduced-power-checks`. All new arguments have `checked_by` empty (none given).

## Effect on the map

`pmap.py lynchpins classicism --background none`: open questions with up to two premises went
from **57833 to 56243 (1590 settled)**. `validate` is OK. The engine finds no model conflicts. Only
the models listed below changed their verdicts, and none lost a verdict. The two off-limits
conjectures (FWI ⇒ Finitude/Actuality, Relational Choice ⇒ Transversal Choice) are still
unsettled.

## Answers

| Model | Principle | Verdict | How |
|---|---|---|---|
| reduced-power-retraction | □Irrecoverability | **fails** | group argument `site-current-truths` |
| reduced-power-stack | Irrecoverability | **fails** | own argument `alternating-layers` |
| reduced-power-stack | □Irrecoverability | **fails** | derived from the above |
| reduced-power-stack | □Atoms are strong atoms | **holds** | own argument `atoms-and-two-hat-guard` |
| reduced-power-stack | Atoms are self-atoms (t) | **holds** | derived |
| reduced-power-stack | Truths are 5-necessary | **holds** | derived from □Truths are two-hat necessary (same argument) |
| …-with-cantor-loops | ND | **holds** | own argument `injective-arrows` |
| …-with-cantor-loops | Irrecoverability | **holds** | derived (ND ⇒ 5 ⇒ B ⇒ Irrecoverability) |
| …-with-cantor-loops | Grz, □Grz | **fail** | derived: B with a contingent truth refutes Truths are ND-necessary |
| …-with-cantor-loops | Everything Entails Its ND-Necessity | **fails** | derived, same |
| …-with-cantor-loops | □Irrecoverability | **fails** | group argument `site-current-truths` |
| …-with-cantor-loops | □Atoms are strong atoms | **holds** | own argument `site-atoms` |
| …-with-cantor-loops | Truths are 5-necessary (extra) | **fails** | own argument `all-loops-operator` |

The group argument also gives □Irrecoverability failing in mixed-reduced-power-retraction,
universal-boolean-retraction, boolean-retraction-disagreeing-arithmetic and
boolean-retraction-fixed-ch, all new. It is gated `when: {ground: [universe]}`.

Further derived changes:
- **Cantor loops:** B, 5, .2, .3, Vicinity, pure and signature B, the necessary self-atom/strong-atom
  principles and □Potential Infinity (t) now hold. Maximalism (pure and signature),
  Possibility+, (Possibly) Witnessed Possibility, Separated Structure, McKinsey, Truths are
  ND-/two-hat-/5-necessary and their boxed forms now fail.
- **Stack:** Atoms are strong atoms and Atoms are self-atoms (r and t, both plain and boxed) now
  hold, and so do Truths are two-hat and 5-necessary (plain and boxed).

## Proofs in brief

Each proof is recorded as an argument and in a new section at the end of the model's write-up
(`writeups/reduced-power-retraction.md`, `reduced-power-stack.md`,
`reduced-power-retraction-with-cantor-loops.md`).

- **□Irrecoverability fails at the sites** (`groups/reduced-power-retractions.yaml`,
  `site-current-truths`). At a site, take $p$ = (actual value 1, return coordinate $x$), where
  $x$ is false at every loop and has a full germ (and is bottom at any terminal or old-model
  coordinate).
  - $p$ is false at every later root and true at every site entered from one. So the worlds the
    site sees where $p$ is true are all sites.
  - At such a site, the current-only truth $q$ = (1, ⊥) becomes impossible after the return.
    Going return → entrance loses $p$ and then regains it where $q$ is impossible. So no world
    witnesses Irrecoverability for $p$.
- **Stack, Irrecoverability fails.** The worlds are $j^m$ (clusters with their $h_sj^m$), and they
  form an ω-chain.
  - Take $p$ with truth value 1 in the even layers, 0 in the odd layers, and 0 forecasts.
  - At each $j^m$ where $p$ is true, the layer-0 atom $q$ is true. But $j^2q=\bot$ where $p$
    comes back.
- **Stack, atoms and two-hat necessity.** At every relational type the atoms are the entities with
  a single singleton in one layer. Returns and entrances shift such an atom (or kill it), so
  every atom is strong.
  - The true layer-0 atom $a$ guards every truth. Away from the base, either its image is ⊥ or
    it is a deeper atom that is ND-impossible (witness $v:=a$ itself).
  - Both sentences are closed, and so necessary.
- **Cantor loops, ND.** Every arrow from the root, followed by a return if it ends at a site, is a
  family of loop translates of the diagonal. So it is injective.
- **Cantor loops, strong atoms.** The roots are atomless at every type (split a clopen set). The
  site order is the product $\mathcal P(A^s)\times$(root order), so its atoms are
  $(\{\bar a\},\bot)$. These decide everything and go to ⊥ at the return. Łoś covers the later
  stages.
- **Cantor loops, Truths are 5-necessary fails.** This is Codex's S5 operator for
  cantor-loops-with-reduced-returns-and-maximalist-exits without its old model.
  - The operator is "true at all loops" at roots and the identity at sites.
  - A truth with a proper clopen loop table fails it.

## Records found wrong

None found. The stack write-up's "Other facts" still lists Irrecoverability, the atom principles
and 5-/two-hat necessity as "Not settled here". That text is Fable's and I left it unchanged; a
new section after it settles them. Someone may want to update that sentence.

## What I would try next

- Finitude in the Cantor-loops model, and □Finite Inextensibility there. Its sites carry
  infinite rigid classes, as in the plain retraction, so the boxed form presumably fails.
- Whether the countable-ground members (generic entrances) also fail □Irrecoverability. The
  site argument looks the same, but I did not check those constructions, so the group argument
  is gated to `ground: universe`.
- The stack's remaining unknowns: Analytic Necessitism and Mathematical Possibilism.
