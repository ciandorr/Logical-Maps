# □Self-atoms are atoms ⇒ □Self-atoms are strong atoms

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.necessary_self_atoms_are_atoms_r_implies_necessary_self_atoms_are_strong_atoms_r`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; checked by Two other GPT-6 researchers independently checked the modal scopes and the argument at arbitrary relational types..</p>

## Premises

- **□Self-atoms are atoms.** Necessarily, at each relational type, every self-atom is an atom.

## Conclusion

- **□Self-atoms are strong atoms.** Necessarily, at each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.

## Proof

By 4 the premise gives its own necessitation, so by necessitation and K it suffices to derive, from the premise, that self-atoms are strong atoms. Let $X$ be a self-atom. By 4 its clause $\Box(\exists X\to\operatorname{Atom}(X))$ holds necessarily, so necessarily $X$ is $\bot$ or a self-atom, and hence, by the premise, $\bot$ or an atom. Since $X\ne\bot$, $X$ is a strong atom ([[atom-instance-proposition]]).

## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.
- **Dorr and Opus, 30 Oct** — Cian Dorr's self-atoms and the 30 October instance-proposition argument of Claude Opus 5.5 prompted by Cian Dorr.

<p class='cert'>Record: <code>topics/classicism/results/necessary-self-atoms-are-atoms-r-implies-necessary-self-atoms-are-strong-atoms-r.yaml</code></p>
