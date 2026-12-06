# The interval below a self-atom

For a self-atom $X$ at any relational type, write $\exists X=\exists\bar x.\,X[\bar x]$. The Boolean interval below $X$ is canonically order-isomorphic to the interval below $\exists X$ at propositional type. The two maps are

$$
 Y\longmapsto\exists\bar x.\,Y[\bar x],
 \qquad q\longmapsto \lambda\bar x.\,q\land X[\bar x].
$$

Both maps preserve entailment. For $q\le\exists X$, $(\exists\bar x.\,q\land X[\bar x])=q\land\exists X=q$. Conversely, fix $Y\le X$; we show $Y=\lambda\bar x.\,(\exists\bar y.\,Y[\bar y])\land X[\bar x]$. Necessarily, if $Y$ is instantiated, so is $X$, which is then an atom since it is a self-atom; as $Y\le X$ and $Y\ne\bot$, $Y=X$, and so $Y$ and that relation are coextensive. If $Y$ is uninstantiated, so is that relation. Intensionality makes them identical. (This generalizes the argument for [[self-atoms-are-strong-atoms-t-implies-self-atoms-are-strong-atoms-r|the result that if propositional self-atoms are strong atoms, so are relational ones]].)

In particular a self-atom $X$ whose existential generalization $\exists X$ is a strong atom is itself strong. Necessarily, if $X$ is possible, so is $\exists X$, which is then an atom; $X$ is still a self-atom (by 4), so the interval isomorphism makes $X$ an atom. And necessarily, if $X$ is impossible, $\exists X$ is too.

Now suppose atoms are self-atoms at all relational types and propositional atoms are strong. For any atom $X$, its existential generalization is a propositional atom by the [[atom-instance-proposition|instance-proposition lemma]], hence a strong atom. And $X$ is a self-atom, so it is a strong atom by what we just showed.

The same calculation gives the corresponding result for the Atomicity principles, which say that there are atoms of the relevant kind below every non-bottom entity: [[self-atomicity-r|Self-Atomicity]] at all relational types and [[strong-atomicity-r|Strong Atomicity]] at propositional type imply Strong Atomicity at all relational types. Below any non-bottom relation pick a self-atom $X$, and below $\exists X$ pick a strong propositional atom $w$. Let $X_w:=\lambda\bar x.\,w\land X\bar x$; its existential generalization is $w\land\exists X=w$, so $X_w\ne\bot$. Necessarily, if $X_w$ is instantiated, it is a non-bottom subrelation of $X$, which is then an atom, so $X_w=X$. Thus $X_w$ is itself a self-atom, and since its existential generalization $w$ is a strong atom, $X_w$ is a strong atom by what we showed above. This proves Strong Atomicity at the original relation type. Each implication gives its boxed counterpart by necessitation and K.

The two mixed-premise implications are by OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026. Cian Dorr checked the argument and did some rewriting of the prose on 30 November 2026.
