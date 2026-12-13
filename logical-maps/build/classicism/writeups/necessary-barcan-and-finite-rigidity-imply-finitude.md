# □BF ∧ Finite Rigidity ⇒ Finitude

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.necessary_barcan_and_finite_rigidity_imply_finitude`; produced by Cian Dorr, 9 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 9 December 2026.</p>

## Premises

- **□BF.** Necessarily, the Barcan Formula holds at every type. The predicate formulation closes the formula schema using lambda abstraction.
- **Finite Rigidity.** Every rigid relation, including a proposition, is finite.

## Conclusion

- **Finitude.** Every type is finite: for every tuple of types, including a single type, the universal relation is finite.

## Proof

□BF makes $T:=\lambda\bar x^{\bar\sigma}\,.\,\top$ rigid at every tuple of types $\bar\sigma$: it is necessarily weakly persistent, trivially, and necessarily weakly inextensible, since weak inextensibility of $T$ is $\forall X\,.\,(\forall\bar x\,.\,\Box X\bar x)\to\Box\forall\bar x\,.\,X\bar x$, BF applied once for each place, and □BF makes that necessary. Finite Rigidity makes $T$ [[finite-relations|finite]].

## Notes

Given □BF, Finite Rigidity therefore amounts to Finitude. Since Finite Weak Rigidity implies Tame Rigidity, and Tame Rigidity with BF gives □BF, this also gives BF + Finite Weak Rigidity ⇒ Finitude. Replaces the result that □BF, Finite Rigidity and the Axiom of Infinity (type $e$) are jointly inconsistent.

## Sources

- **Dorr 9 Dec** — Cian Dorr, suggestion of 9 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/necessary-barcan-and-finite-rigidity-imply-finitude.yaml</code></p>
