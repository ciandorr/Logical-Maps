# M7 report: models without Weakly Inextensible Comprehension

Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026. Branch
`cloud/m7-wic-countermodels`.

## Summary

| Question | Answer |
| --- | --- |
| □Finite Inextensibility ⇒ Weakly Inextensible Comprehension | **Refuted** by `reduced-power-stack-with-cantor-loops` |
| Axiom of Infinity (e) ∧ □Finite Weak Rigidity ⇒ WIC | **Refuted** by the same model |
| □Countable Boolean Completeness (t) ∧ □Finite Weak Rigidity ⇒ WIC | **Unresolved** (notes below) |

## What I recorded

- New model `topics/classicism/models/reduced-power-stack-with-cantor-loops.yaml`. It has no group:
  the prose points to `reduced-power-stack`, `reduced-power-retraction-with-cantor-loops` and
  `cantor-loops-with-reduced-returns-and-maximalist-exits`. It has seven arguments: closed sentences,
  finite inextensible relations, finite weakly rigid relations, loop-invariant extensions,
  clopen bounds, choice at zero, and truth without ND-necessity.
- A hand-written write-up, `topics/classicism/writeups/reduced-power-stack-with-cantor-loops.md`,
  covering the construction, the verification of C, the necessity lemma and every verdict.
- Credit: "Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 12 December 2026", with
  `checked_by: []`. The record credits the stack to Fable 5.2 (prompted by Cian Dorr) and the
  Cantor loops to Codex (prompted by Daniel Kodsi).

Recorded verdicts. The engine derives the rest, for example □FR, ¬Actuality, ¬FWI's
consequences, ¬Inextensible Comprehension and ¬Weak Rigid Comprehension.

- holds: □Finite Inextensibility, □Finite Weak Rigidity. Both are closed sentences, so the
  argument records the unboxed principle and the necessity follows; the engine reports
  `necessary-finite-inextensibility-r` and `necessary-finite-weak-rigidity-r` as holding.
- holds: □Axiom of Infinity (e) (and at t), No Contingency (signature), Atomlessness,
  Transversal Choice.
- fails: Weakly Inextensible Comprehension, Finite Weak Inextensibility, Countable Boolean
  Completeness (t), Truths are ND-necessary.

## The construction in brief

The construction is the reduced-power stack (layers with forecasts, returns $j$, entrances $h_n$)
over infinitely many individuals, which every move fixes. Each entity is then made a locally
constant function from the Cantor group $G$ to stacks. Two rules govern it:
- The loop $g$ translates an entity.
- An entity at $g$ is applied to the argument's translate by $g$.

Loops commute with $j$ and $h_n$, so necessity is truth at every image $g\,h_s\,j^m$, for almost
all $s$.

- **□FI and □FWR.** The stack's two forecast arguments go through loop by loop. Their testers are
  constant in $g$ (or, in case 1 of FI, translated by $g$). For each loop $g$ and each tuple $e$,
  $h_n(ge)=b_n$ happens for only finitely many $n$, by injectivity of $h_n$. Both principles are
  closed sentences, so they are necessary.
- **¬WIC.** Suppose $Y$ is weakly inextensible with actual extension $E$. For $a\notin E$, take
  the tester that is full except that its layer-0 extension at $g$ omits $ga$. It is locally
  constant, and it necessarily accepts every member of $E$. So $E^{Y(g)}_0\subseteq g[E]$ for all
  $g$. Then $E$ is invariant under an open subgroup. The truth predicate $\lambda p\,.\,p$ has no
  such invariance, because a clopen proposition is true at 0 and false at a nearby $g$. This is
  Codex's argument from the "Finite weakly rigid bounds" section of the
  cantor-loops-with-maximalist-exits write-up, transplanted.
- **¬FWI (checked, as required).** $\lambda p\,.\,w$, with $w$ = "layer-0 truth at every loop,
  nothing else", is weakly inextensible and infinite. So the model is not a model of FWI without
  Finitude, and it does not touch the off-limits conjecture. It does not touch Relational Choice ⇒
  Transversal Choice either, since Transversal Choice holds.

## Effect on the map

- Validation: OK. No model conflicts (0 before, 0 after).
- Other models' verdicts are unchanged, since only new files were added.
- Lynchpin counts (`python3 scripts/pmap.py lynchpins classicism --background none`), questions with up to two premises: **57,833 open before, 54,926 after, so 2,907 settled**. Of these, 2,787 come from the verdicts on finiteness and WIC, and 120 more from the failure of Truths are ND-necessary. Examples include the three core rows □FI ⊬ WIC, □FR ⊬ WIC and □FWR ⊬ WIC; AoI(e) ∧ □FWR ⊬ WIC; FI ∧ AoI(e) ⊬ WIC; Atomlessness ∧ □FI ⊬ WIC; and so on.
- The off-limits conjecture FWI ⊬ Finitude is still open (rank #12999, 12 / 9817). Relational Choice ⊢ Transversal Choice is untouched.

## Q2: □CBC_t ∧ □FWR ⇒ WIC (unresolved)

- Consistency is unknown. No recorded model has CBC_t (even unboxed) together with FWR and
  ¬Finitude. The principal-entrance models have CBC_t and FI but fail FWR, and they have finitely
  many propositions. So the question might be settled positively, by proving
  □CBC_t ∧ □FWR ⇒ Finitude, or ⇒ Actuality.
- A counterexample needs infinitely many propositions. If there are finitely many, the conjunction
  of the truths is a true atom, which gives Actuality and hence WIC. It also needs a countably
  complete algebra with no true atom, for example a σ-algebra of loop tables. Sets in $2^{\omega_1}$
  that depend on countably many coordinates give one. The WIC-failure argument above survives that
  change, since it only needs the invariance lemma for a subgroup fixing countably many coordinates.
- The obstacle is FWR. Every FWR mechanism on the map is the forecast diagonal: a tester omits
  $h_n e_{k(n)}$, so each $e$ is excluded at a negligible set of indices while the diagonal is not
  negligible. That requires the negligible ideal not to be σ-complete, and it puts
  $\mathcal P(\mathbb N)/\mathrm{fin}$-like quotients into the propositions, through the forecasts
  of truth values. That kills CBC_t. With a σ-complete ideal (indices $\omega_1$, countable sets
  negligible) the forecast algebra is countably complete, but the diagonal breaks. Take entry delays
  $N_\beta=[0,\beta]$ for $\omega_1$ chosen instances $e_\beta$. Any choice $k(\alpha)$ with
  $\alpha\notin N_{k(\alpha)}$ is regressive, so by the pressing-down lemma it is constant on a
  stationary set, and some $e$ is excluded non-negligibly. So FWR plausibly fails for such
  forecasts.
- Next I would do one of two things. One is to look for a proof that □CBC_t ∧ FWR (with AoI-t)
  forces a weakly rigid relation with infinite extension, by taking pointwise LUBs of haecceity
  propositions. The difficulty is that the bound must hold at worlds with nonstandard numbers,
  which is a Barcan step over the numbers. The other is to find a new FWR mechanism that does not
  come from forecasts modulo a non-σ-complete ideal.

## Anything wrong in existing records

None found. One note on what I read:
- The stack write-up says that "Weak inextensibility alone does not give finiteness: for any X,
  λz. α ∧ Xz is weakly inextensible". That is correct.
- The validator notes on my record were addressed. I removed a derivable verdict and dropped the
  record link from `definition`.
