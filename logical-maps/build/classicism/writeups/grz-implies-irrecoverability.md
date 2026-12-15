# Grz ⇒ Irrecoverability

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.grz_implies_irrecoverability`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.

## Conclusion

- **Irrecoverability.** Every truth could be true in such a way that, once it has been given up, it can be regained only at worlds from which everything now true is still possible.

## Proof

Let $p$ be true. Grz gives a world with $p\land\Box(\neg p\to\Box\neg p)$. There, at every later world where $\neg p$ holds, $\Box\neg p$ holds, so $\Box(p\to\Diamond q)$ holds vacuously for every $q$; this is the matrix of Irrecoverability.

## Sources

- **Dorr and Claude 7 Dec** — Cian Dorr and Claude Opus 5.5 (Anthropic), discussion of 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/grz-implies-irrecoverability.yaml</code></p>
