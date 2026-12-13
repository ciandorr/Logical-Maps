# Moving the first failure of modal induction

[Report](../README.md) · [Index of notes](README.md) · [Lean sources](../lean/)

This uses C alone through §2. The consequence in §3 uses RC and the assumed failure of TC.

## 1. Refinements and a fixed set of labels

Let $r$ strictly well-order $D$ at the current point. Take $r$ false off $D\times D$ there, by restricting the relation before starting. Write $r_p(b,a)=p\land r(b,a)$ and $A_p(a)$ for modal accessibility of $a$ for $r_p$, as defined in the modal-recursion note.

If $\Box(q\to p)$ then $A_p(a)\to A_q(a)$. In general if $s$ is necessarily contained in $t$ then every modally progressive predicate for $s$ is progressive for $t$, also at all later points. Apply this to the two restricted relations. Further, if $s$ agrees with $r$ in current extension, put $p=\forall x,y(r(x,y)\leftrightarrow s(x,y))$. Then $p$ is true and $r_p$ is necessarily contained in $s$. Thus for a fixed presentation, finding a currently coextensive relation with modal accessibility throughout $D$ is equivalent to finding a single true $p$ with all these labels accessible for $r_p$. This concerns the original labels and all actual edges of $r$. A differing presentation of the same order type can use different labels.

For true $p$, the $A_p$-members of $D$ form an initial part. This follows from heredity of modal accessibility and the fact that $r_p$ has all the original edges currently.

## 2. First missed labels

Suppose no one true guard works on all of $D$. For each true $p$ take the first $m_p\in D$ lacking $A_p$. This is a represented graph by the ordinary internal well-order, and each $b$ with $r(b,m_p)$ satisfies $A_p(b)$. For any $a$ put
$$
 G(p,a)=p\land\forall b\,(r(b,a)\to A_p(b)).
$$
Then $A_{G(p,a)}(a)$ is a theorem, whether or not the new guard is true. Indeed, necessarily every predecessor under the new guard has $A_p$ by the definition of the guard, hence accessibility under the new guard by the refinement lemma. Apply modal progressivity of accessibility itself.

In particular $q=G(p,m_p)$ is true and $m_q$ is strictly above $m_p$. More generally the first missed position never moves down when the guard is strengthened. Write
$$
 I=\{a\in D:\exists p\,(p\land A_p(a))\}.
$$
The set $I$ is an initial part with no last label. The $m_p$ all belong to $I$ and are cofinal there. If any admitted family of true propositions refines every truth in the order $\Box(q\to p)$, it suffices to take $m_p$ from that family. Indeed for each $a\in I$ refine a guard making it accessible. The refined guard still makes $a$ accessible, so its first missed label lies above $a$. This cofinality argument also applies to a family assigned by a graph currently single-valued, since the output proposition need only be used in the current calculation.

## 3. Lengths and limits

Every strict segment of $I$ has a modally accessible presentation, by definition and heredity. If a basis of truths is indexed by an order of already accessible length, then the length of $I$ is itself accessible **on some presentation**. Take the sum over that index order of accessible copies of the segments below the corresponding first missed positions. The tagged sum argument in the modal-compression note applies. Each position of $I$ lies below some such cut, so the sum dominates $I$ by comparison. Restrict the sum if necessary. Equivalently, use regularity of the cut $\Lambda$ there.

If the original order has no accessible presentation at any type and such a basis exists, $I$ must therefore end strictly before the original order ends. The theorem does not give a single true guard on the original labels of $I$. The operation at the start of §2 produces a guard using the particular missed label as a parameter. Replacing that parameter by a graph that selects the first missed label anew at every point need not preserve the argument. Nor is a conjunction of arbitrarily many truths automatically available with a fixed interpretation of its index family.

## Verification

`ExtendGuard.lean` has 16 theorems passing both repository audits, including the gate construction, strict advance and cofinality for a term-indexed basis. It uses heredity from `TowerRec.lean`. Section 3 is an order comparison argument using the previous compression and sum theorems. Nothing here rules out a proper $I$.
