# Self-Atomicity ∧ Strong Atomicity (type t) ⇒ Strong Atomicity

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.self_atomicity_r_and_strong_atomicity_t_imply_strong_atomicity_r`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two other GPT-6 researchers independently checked the modal scopes and the argument at arbitrary relational types..</p>

## Premises

- **Self-Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a self-atom: a possible entity that necessarily, if instantiated, is an atom.
- **Strong Atomicity (type t).** Every possible proposition is entailed by a strong atom, one that is possible and necessarily entails every proposition or its negation.

## Conclusion

- **Strong Atomicity.** At each relational type, every possible entity (one distinct from bottom) is entailed by a strong atom: a possible entity that necessarily entails every entity of the type or its negation. The right-to-left direction is a theorem of C; the principle records the substantive direction.

## Proof

Let $R\ne\bot$ be a relation. By Self-Atomicity choose a self-atom $X\le R$; then $\exists X\ne\bot$, so by Strong Atomicity at type $t$ choose a strong atom $w\le\exists X$. Put $X_w:=\lambda\bar x.\,w\land X\bar x$. Then $X_w\le R$ and $\exists X_w=w\land\exists X=w$, so $X_w\ne\bot$. Necessarily, if $X_w$ is instantiated, it is a non-bottom subrelation of $X$, which is then an atom, so $X_w=X$ and $X_w$ is an atom. So $X_w$ is a self-atom whose instance proposition is a strong atom, and hence a strong atom.

## Notes

The last step, that a self-atom with a strong instance proposition is a strong atom, is shown in [[atoms-are-self-atoms-r-and-atoms-are-strong-atoms-t-imply-atoms-are-strong-atoms-r]]; it generalizes [[self-atoms-are-strong-atoms-t-implies-self-atoms-are-strong-atoms-r]].

## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.
- **Dorr and Opus, 30 Oct** — Cian Dorr's self-atoms and the 30 October instance-proposition argument of Claude Opus 5.5 prompted by Cian Dorr.

<p class='cert'>Record: <code>topics/classicism/results/self-atomicity-r-and-strong-atomicity-t-imply-strong-atomicity-r.yaml</code></p>
