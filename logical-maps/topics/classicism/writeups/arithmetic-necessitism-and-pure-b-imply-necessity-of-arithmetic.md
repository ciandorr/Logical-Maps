# Arithmetic Necessitism and pure B imply Necessity of Arithmetic

Fix a type $\sigma$. Write $N$ for its Frege numbers, $I^*$ for their
Peano condition, and $I$ for $\Diamond I^*$. B is used only for the closed
pure sentence $I$.

By the [equivalent forms of Potential Infinity](../index.html#background/arithmetic),
C proves $I\leftrightarrow I^*$. Since $I$ is $\Diamond I^*$, C also proves
$\Diamond I\leftrightarrow I$, by T and 4. So the B instance
$I\to\Box\Diamond I$ gives $I\to\Box I$, hence $I\to\Box I^*$. If $I$ is
impossible, $\Box(I\to A)$ for every sentence $A$. Otherwise $I$ is true, and
so $\Box I^*$.

In that case Arithmetic Necessitism makes $N$ rigid. In particular, if every
number necessarily has a property $X$, then necessarily every number has $X$.
This is the conclusion of Goodsell's Lemma 8, the only place his argument uses
Countable Boolean Completeness, so his proof of Theorem 9 gives
$\Box(I\to A)\lor\Box(I\to\neg A)$ for each arithmetical sentence $A$.
[Goodsell's Lemma 8 and Theorem 9](countable-boolean-completeness-implies-necessity-of-arithmetic.html)

OpenAI Codex (GPT-6), prompted by Daniel Kodsi, obtained this combination
of the pure B instance with Arithmetic Necessitism's restricted
quantification on 26 November 2026, using Zachary Goodsell's arithmetic
persistence and formula induction. Two additional GPT-6 research agents
independently reviewed the argument.
