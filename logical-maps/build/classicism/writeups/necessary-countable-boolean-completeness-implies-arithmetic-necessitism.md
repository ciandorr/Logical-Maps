# Necessary Countable Boolean Completeness implies Arithmetic Necessitism

Fix a type $\sigma$, including $e$. Write $N$ for the Frege numbers at
$\sigma$, $\nu=(\sigma t)t$ for their type, and $s$ for successor. Necessary
Countable Boolean Completeness makes $N$ rigid even without the antecedent
$\Box I^*_\sigma$, and so gives Arithmetic Necessitism at $\sigma$.

The two ingredients are Lemmas 3 and 8 of Zachary Goodsell's *Arithmetic is
Necessary* (draft of 5 June 2024), included in the map's
[proof of his Theorem 9](countable-boolean-completeness-implies-necessity-of-arithmetic.html).

1. *Persistence* (Lemma 3). $\forall n.\,Nn\to\Box Nn$ is a theorem of C, by
   induction on $\lambda n.\,\Box Nn$. Its necessitation says that $N$ is
   persistent.
2. *Weak inextensibility* (Lemma 8; [[weakly-inextensible-numbers]]). The
   haecceities $H_n=\lambda k.\,k=n$ of the numbers are countable relative
   to $\sigma$, as the relation between $H_n$ and $n$ witnesses, so Countable
   Boolean Completeness gives them a least upper bound $Z$ at type $\nu t$.
   Then $\Box Z0$ and $\Box Z(sn)$ for every number $n$. The latter makes
   $\lambda k.\,Z(sk)$ another upper bound, so $\Box\forall k.\,Zk\to Z(sk)$,
   and induction under the box gives $\Box\forall k.\,Nk\to Zk$. If every
   number necessarily has $X$, then $X$ is an upper bound too, so $Z\le X$ and
   $\Box\forall k.\,Nk\to Xk$.

So the instance of Countable Boolean Completeness at $(\sigma,\nu t)$ implies
that $N$ is weakly inextensible. Necessitating this implication and applying
K, the boxed instance implies that necessarily $N$ is weakly inextensible,
that is, that $N$ is inextensible. With persistence, $N$ is rigid.

Necessary Boolean Completeness suffices a fortiori, since it includes the
countable instances.

## Paper references

- **Proof: [Arithmetic is Necessary](https://doi.org/10.1007/s10992-024-09760-9).** Goodsell, Zachary (2024). Arithmetic is Necessary. Journal of Philosophical Logic 53(4), pp. 1145–1159. DOI 10.1007/s10992-024-09760-9. Imported from the draft dated 5 June 2024, 28 pages. Derives the necessity of arithmetic in the logic HKC (H plus K plus Countable Boolean Completeness) and shows that Boolean Completeness is inconsistent with the maximalization of any recursively enumerable extension of HK consistent with I, answering the question of Classicism, §2.6. Locators still refer to the draft's pages and numbering, pending a check against the published version. — §5, Lemmas 3, 4 and 8, pp. 14–19
