# BF (type t) ∧ Grz ⇒ □Grz

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.barcan_t_and_grz_imply_necessary_grz`; produced by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026; recorded by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 7 December 2026.</p>

## Premises

- **BF (type t).** If every proposition necessarily has a property, then necessarily every proposition has it.
- **Grz.** The Grzegorczyk axiom: every truth could be true and necessarily impossible if false.

## Conclusion

- **□Grz.** Necessarily, every truth could be true and necessarily impossible if false.

## Proof

Write $G(p):=p\land\Box(\neg p\to\Box\neg p)$. For each $p$, put $s:=p\land\neg\Diamond G(p)$. As in the self-recurrence form of [[grz]], $s$ is necessarily self-recurring: wherever $s$ holds, T gives $\neg G(p)$, so a later world has $\neg p$ and a world after it has $p$, where $\neg\Diamond G(p)$ persists by 4. Grz in that form gives $\Box\neg s$, that is, $\Box(p\to\Diamond G(p))$. This holds for every $p$; BF (type $t$) with $X:=\lambda p\,.\,p\to\Diamond G(p)$ moves the quantifier inside the box.

## Notes

The first part, that Grz is necessary *de re*, uses no BF. In [[full-folded-involution]], where BF (type $t$) fails, Grz holds and □Grz fails.

## Sources

- **Dorr and Claude 7 Dec** — Cian Dorr and Claude Opus 5.5 (Anthropic), discussion of 7 December 2026.

<p class='cert'>Record: <code>topics/classicism/results/barcan-t-and-grz-imply-necessary-grz.yaml</code></p>

## Paper references

- **Background: Classicism.** Bacon, Andrew, and Cian Dorr (2024). Classicism. In Peter Fritz and Nicholas K. Jones (eds), Higher-Order Metaphysics, Oxford University Press, pp. 109–190. The map was built from the draft dated 16 May 2023, 87 pages, which does not differ materially from the published version; all page, proposition and footnote locators in this map refer to that draft's numbering. — §1.5, pp. 16–17. Necessitation of theorems, K and 4.
