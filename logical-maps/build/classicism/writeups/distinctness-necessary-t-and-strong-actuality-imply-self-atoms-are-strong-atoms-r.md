# ND (type t) ∧ Strong Actuality ⇒ Self-atoms are strong atoms

<p class='cert'>Result — Source: Misc., Lean `Classicism.Map.distinctness_necessary_t_and_strong_actuality_imply_self_atoms_are_strong_atoms_r`; produced by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; recorded by OpenAI Codex (GPT-6), prompted by Daniel Kodsi; checked by Two other OpenAI Codex researchers independently checked the use of propositional ND, selfhood and the strong actual atom with new parameters..</p>

## Premises

- **ND (type t).** Distinct propositions are necessarily distinct.
- **Strong Actuality.** There is a true strong atom: a true proposition that necessarily entails every proposition or its negation.

## Conclusion

- **Self-atoms are strong atoms.** At each relational type, every self-atom is a strong atom: it necessarily entails every entity of the type or its negation.

## Proof

Let $a$ be a true strong atom and $X$ a self-atom of a relational type. Since $a\ne\bot$ and $\exists X\ne\bot$, ND at type $t$ makes both necessary: necessarily $\Diamond a$ and $X\ne\bot$. Suppose that possibly some $Y$ has $X\land Y\ne\bot$ and $X\land\neg Y\ne\bot$, and take a world where this is so. There it is possible that $X\land Y$ is instantiated; then $X$ is instantiated, hence an atom, so $X\le Y$, which, being an identity, is necessary; and $\Diamond a$. So, by 4, it is possible there that $a$ and $X\le Y$. Likewise it is possible there that $a$ and $X\le\neg Y$, and so, as $X\ne\bot$, that $a$ and $X\not\le Y$. But by 4, $a$ is still a strong atom there, so it entails either the proposition that $X\le Y$ or its negation, a contradiction. Hence necessarily $X$ decides every $Y$, and $X$ is a strong atom. In particular the result applies under Gallin Extensional Comprehension, by its recorded implications to ND and Strong Actuality.

## Sources

- **Codex via Kodsi, 27 Nov** — OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026.

<p class='cert'>Record: <code>topics/classicism/results/distinctness-necessary-t-and-strong-actuality-imply-self-atoms-are-strong-atoms-r.yaml</code></p>
