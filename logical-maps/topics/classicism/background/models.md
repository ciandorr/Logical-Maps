# Models

Most of the map's models are *action models*, the models of C introduced in *Classicism*, §3.5
(pp. 58–61), with the variations described in its Appendices D and E. This page states the
definition in the form the model records use, and fixes the vocabulary their descriptions share.
A model's or group's description that uses one of the terms defined here links to it.

## Action models

::: definition {#action-model}
title: action models
sources: Classicism, §3.5, pp. 58–61
---
An action model is built on a *rooted category*: a category $\mathcal C$ with a designated
object $W_0$, the *base object*, from which every object can be reached by some arrow. Think of
an object as a kind of world and of an arrow $h:W\to V$ as a way in which a world of kind $W$ can
see a world of kind $V$; several arrows may connect the same two objects.
For each type $\sigma$ there is an *action* of $\mathcal C$: a set $W^\sigma$ for each object $W$ (required to be nonempty),
the entities of type $\sigma$ available there, and for each arrow $h:W\to V$ a function
$h^\sigma:W^\sigma\to V^\sigma$, the *transport* along $h$, respecting identity arrows and composition.
The type-$e$ action is chosen freely (the *individuals* of an object $W$ are the elements of $W^e$). At type $t$, a
proposition at $W$ is a set of arrows with source $W$, the arrows "at which it is true", and its
transport along $h:W\to V$ is $\{i:i\circ h\in p\}$. At a functional type, the elements of the domain are sets of *tagged tuples*, see below.

An action *premodel* may restrict the domains at types other than $e$ to any subsets closed under transport; it is an action *model* when every
term of the language denotes, which amounts to closure of the domains under application and
the logical constants. 

The *full* action model on a category and a type-$e$ action restricts
nothing, and is always a model.

A term of type $\tau$ is assigned an denotation in $W^\tau$ relative to an arrow $h:W_0\to W$ and an assignment $g$ that assigns an element of $W^\sigma$ to each type-$\sigma$ variable free in the formula.  A type-$t$ term (formula) *holds* at $W$ when $1_W$ belongs to
the proposition it denotes. A model's verdicts are read at its *evaluation point*, the identity
arrow $1_{W_0}$ of its base object. (Records name the base object variously ($r$, "the root",
$\star$, …).)   

$\Box p$ is true at $W$ just when $p$ contains
every arrow out of $W$. So the objects reachable from $W$ play the role of accessible worlds,
and an arrow from an object to itself other than the identity is another way of seeing a world
of the same kind; a category with exactly one arrow between any two objects is an S5 cluster.
A category with one object is a monoid, and a one-object action model is an $M$-set model.
:::

::: definition {#tagged-tuples}
title: tagged tuples, extensions and transport
---
At a relational type $\tau=\bar\sigma t$, an entity at $W$ amounts to a set $X$ of *tagged tuples*
$\langle\bar x,h\rangle$, where $h:W\to V$ is an arrow out of $W$ and $\bar x$ a tuple of entities at
$V$ of types $\bar\sigma$: $X$ holds of $\bar x$ at the world reached by $h$. Every such set is a
relation of the full model. The *extension* of $X$ at $h$ is $\{\bar x\mid\langle\bar x,h\rangle\in X\}$.
The extension of $X$ simply, its *actual extension* where that needs saying, is its extension at the
identity arrow $1_W$. The assignment of extensions to arrows is the entity's *profile*. Transport
along $f:W\to U$ reindexes: the extension of $f^\tau X$ at $h$ is the extension of $X$ at $h\circ f$.
So an entity at $W$ is determined by its actual extension together with its transports along the
arrows out of $W$, and a construction can describe an entity by giving these as separate
*coordinates*.
:::

The arrows act on individuals, and hence on tuples: a non-injective arrow identifies
individuals (Distinctness-Necessity fails), a non-surjective one brings in individuals that
are new there (Barcan fails). An individual's *haecceity* is the property of being it.

::: definition {#modal-model}
title: modal models
sources: Classicism, §3.5, pp. 59–60; A Philosophical Introduction to Higher-order Logics (Bacon), Definition 18.1 and Theorem 18.4
---
An action model is a *modal model* when its category has at most one arrow from any object to
any other (a *preorder category*). An arrow out of $W$ is then determined by its target, so we
identify arrows with their target objects, which we call *worlds*. We write $W\le V$ when $V$ is
accessible from $W$. A proposition at $W$ is then a set of worlds accessible from $W$, and
transport along $W\le V$ restricts an entity to the worlds accessible from $V$. Modal models
correspond to the modal models of Bacon's book (Definition 18.1), whose underlying frames are
reflexive and transitive Kripke frames.

Nothing is lost for the logic by working with them. Any action model can be *unravelled* into a
modal model in which exactly the same formulas are true. Its worlds are the finite composable
sequences of arrows starting from the base object, each accessible from its initial segments, and
a sequence takes its domains from the target of its last arrow (*Classicism*, §3.5, p. 60). So
Classicism is complete for modal models. Bacon proves this directly (Theorem 18.4), using a
canonical model whose worlds are maximal consistent theories (Definition 18.8). Unravelling does
not preserve fullness: its outputs are in general neither propositionally nor functionally full.
:::

## Ways of restricting domains

A full action model satisfies many strong principles ([[full-action-models]]); most of the map's
models restrict the domains to make some of them fail. The restriction must leave a model:
closed under transport, and every term denoting. The methods below recur; groups are organized
by them.

::: definition {#pinning}
title: pinning and ideally full models
sources: Classicism, Appendix D, Definitions D.1–D.3 and Proposition D.4, pp. 73–74
---
Suppose the arrows out of each object act on some set of *points* (usually the individuals:
the category is a category of sets and functions). An entity at $W$ is *pinned down* by a set
$S$ of points at $W$ if any two arrows that agree on $S$ treat it alike: membership of an arrow in
a proposition, or an entity's extension at an arrow, depends only on the arrow's values on $S$. Given
an ideal of *pinning sets* at each object (typically the finite sets), the *ideally full* model
admits exactly the entities pinned down by a set in the ideal; by Proposition D.4 it is a model
of C. Such entities are *finitely pinned* when the ideal is that of the finite sets. The points
need not be individuals: an arrow's coordinates can serve, such as a word acting on itself by
concatenation or a numerical tag composed by minimum, so that the coefficient models of
[[words-and-coefficients]] are ideally full too.
:::

::: definition {#symmetry-constraint}
title: symmetry constraints
sources: Dorr, Boolean Completeness does not imply Rigid Comprehension, draft of 30 July 2026, Definitions 15–18
---
Let each object $V$ carry a group $G_V$ of arrows $V\to V$, its *symmetries*. An entity at $W$ is
*symmetric* if, whenever it contains a tagged tuple $\langle\bar x,h\rangle$ with $h:W\to V$, it also
contains $\langle g\bar x,g\circ h\rangle$ for every $g\in G_V$: moving the tuple by a symmetry
together with the world it is tagged at changes nothing. A *symmetry-constrained* model admits
the symmetric entities; a *symmetric ideally-full* model admits those that are symmetric and
pinned down by a set in the ideal. The ideal may differ from object to object: a root whose pins are
smaller sees an old object only through what its symmetries cannot move.
:::

::: definition {#external-support}
title: support under an external group
---
Let a group act on the whole model from outside its category: on the individuals at each
object, and on the objects and arrows (often trivially), compatibly with composition and with
the arrows' action, so that it changes no accessibility. It then acts on the entities of every
type. An entity is *supported* by a set $P$ of support points if every group element fixing
$P$ pointwise fixes it; the model admits the entities with small (usually finite) support. Unlike
a symmetry in the sense above, a group element that fixes the objects moves a tagged tuple
without moving the arrow it is tagged at.
:::

::: definition {#coalesced-sum}
title: roots, coalesced sums and truncations
sources: Classicism, §3.6, Theorem 3.26, pp. 62–64, and Appendix E, Definition E.2, pp. 80–83
---
The *truncation* (or *re-rooting* )of an action model by an arrow $h:W_0\to V$ takes $V$ as the new base object and
drops what $V$ cannot reach; $\Diamond P$ holds just when $P$ holds in some truncation. A *coalesced
sum* of action models lays their categories side by side and adds a new base object, the
*root*, with an arrow into the base object of each (and the composites these force). A root
entity consists of a freely chosen actual extension together with, for each arrow into an old model,
an entity of that model, its transport: the root's domains are as full as they can be given
the old models' domains. Many of the map's constructions add one or more roots in front of old
models in this way, and vary what a root entity may be.
:::

::: definition {#descriptive-coalesced-sum}
title: descriptive coalesced sums
credit: OpenAI Codex (GPT-6), prompted by Daniel Kodsi, 27 November 2026; this formulation, Claude Fable 5.2 (Anthropic) and Claude Opus 5.5 (Anthropic), prompted by Cian Dorr, 28 November 2026
---
Fix a signature $\Sigma$ and extend it to $\Sigma^+$ by adding any fresh individual constants
(at least one if $\Sigma$ has none). Take a family of [[modal-model|modal models]]
$\mathfrak A_1,\mathfrak A_2,\ldots$ of Classicism in $\Sigma^+$, with distinguished worlds
$W_1,W_2,\ldots$, that is *complete*: every sentence of $\Sigma^+$ consistent with Classicism
holds at some $W_i$. For each individual constant $c$ of $\Sigma^+$ fix a nonempty set $I_c$ of
indices containing $0$. The *descriptive coalesced sum* adds one new world, the root $W_0$, with

- **arrows:** its identity, and an *exit* $W_0\to W_i$ for each $i$, followed by any arrow of
  $\mathfrak A_i$; no arrow enters $W_0$ except its identity;
- **individuals:** the pairs $(c,j)$ with $j\in I_c$, the *copies* of $c$; every exit sends a copy
  of $c$ to the denotation of $c$ there, and $c$ denotes $(c,0)$;
- **entities of relational type:** an entity at $W_0$ is a closed term $B$ of $\Sigma^+$, its
  *description* $\overline{\mathbf x}$, together with an arbitrary extension at $W_0$ itself;
  along each exit and beyond, it is what $B$ denotes in $\mathfrak A_i$. A relational constant
  has itself as description.

It is a model of Classicism: beyond $W_0$ a term with parameters denotes what the closed term
obtained by substituting their descriptions denotes, uniformly in the component, and at $W_0$
every extension is admitted. Its root has these features.

1. Maximalism holds at $W_0$: every sentence of $\Sigma^+$ consistent with Classicism holds
   beyond it, and so does every theorem.
2. Away from $W_0$ everything is described by a term: a formula with parameters from $W_0$ holds at
   a world beyond $W_0$ iff the formula with their descriptions substituted holds there.
3. Identity of relational entities at $W_0$ is provable identity of descriptions: if
   $\mathbf x=\mathbf y$ at $W_0$ then $\vdash\overline{\mathbf x}=\overline{\mathbf y}$. (Not for
   individuals: the copies of $c$ are distinct at $W_0$ and identical beyond it.)

With every $I_c=\{0\}$ it is the model [[coalesced-definable-root-signature]]; with every
$I_c=\{0,1\}$, the *doubled-names root*.
:::

::: definition {#sigma-interpretations}
title: interpreting the signature
sources: see [[signatures]]
---
Each model also interprets the constants of the signature Σ. *Σ top*: every constant is
relational and denotes the top element of its type. *Σ true atom*: one constant denotes the
*true atom*, the actual-world proposition $\{1_{W_0}\}$ (true at the evaluation arrow alone; an
atom of the propositions when it is admitted), or the constant relation with that value; the
others denote top. *Glued* constants are described under [[gluing]]. A group usually records
each member at one interpretation and generates its variants at the others.
:::

## Construction vocabulary

The following terms recur in the descriptions of models and groups. Where older records use
other words for the same thing, the entry says so.

::: definition {#roots-and-entrances}
title: roots, entrances, components
---
A *root* is a new base object added in front of previously built structure, with arrows into
it; the model is usually evaluated at the root. A *component* (an *old model*) is a previously
built action model incorporated in this way, its *old point* being its designated
object; its entities and arrows are *old*. An *entrance* is an arrow from a root, or from an
object of the core, into another object, usually an old point; adding an entrance $h$ into an
old model also adds its composites $k\circ h$ with the old arrows $k$. Older records also call an
entrance an *exit*, naming it from the other end. A root entity is often described by its
actual extension together with its *whole value* at each entrance's target: the old entity that is
its transport along that entrance ([[coalesced-sum]]). The *entire* root entity is all of these
coordinates together. A *free-word root* is a root whose loops are the words of a free monoid
([[words-and-coefficients]]), each word with its own entrances.
:::

::: definition {#loops-and-returns}
title: loops, returns, retractions, absorption
---
A *loop* is an arrow from an object to itself other than (or, as "identity loop", including) its
identity. A *return* is an arrow from a later object back to an earlier one, so that the
category is no longer a preorder. A return $j$ is *split*, and the pair a *retraction*, when it
is a left inverse of an entrance $h$: $j\circ h=1$; the entrances $h$ with $j\circ h=1$ for a given
$j$ are its *sections*. (Some group names use "retraction" more loosely, for constructions whose
returns come back to a related object rather than literally splitting an entrance.) An arrow is a
*unit* when it has a two-sided inverse, and *epic* when $u\circ h=v\circ h$ implies $u=v$. An
entrance $e$ *absorbs* a loop $\ell$ at its source when $e\circ\ell=e$; then transport along $\ell$
leaves an entity's whole value at $e$'s target unchanged, so an absorbing entrance sees only
what loops cannot move. Dually, when $g\circ e=e$ for the loops $g$ at $e$'s target, a root
entity's whole value there must be fixed by those loops.
:::

::: definition {#core-and-stages}
title: cores and stages
---
The *core* of a construction is the part of the category built afresh, its objects and the
loops and returns among them, as opposed to the entrances and the old models they lead into;
*extensions at core arrows* are an entity's extensions at core arrows. *Stages* are objects indexed by an ordered set,
typically the integers or the naturals; arrows run at least from each stage to later ones,
and in some constructions back as well.
:::

::: definition {#terminals}
title: sinks and Stone catalogues
---
A *sink* is an object whose only arrows out are its loops. An *extensionalist sink* is one
whose only arrow out is its identity: it is one world, seeing only itself, Extensionalism holds
there, and its domains are those of a Henkin model. That model is often *functionally full*,
with every function from $D_\sigma$ to $D_\tau$ in $D_{\sigma\tau}$ (the full type hierarchy over
its individuals, for instance over the naturals); a *singleton-individual* extensionalist sink
has a single individual. A write-up that has said its sinks are extensionalist may call them
just sinks. A *Stone catalogue* is a family of extensionalist sinks indexed by the points
(ultrafilters) of the Stone space of a Boolean algebra, typically a product of complete Boolean
algebras, with one entrance from the root to each. A root entity's whole values at these sinks
must form a *locally constant section*: a function from the Stone space to the sinks' domains
that is constant on each set of a partition into finitely many clopen sets. A *Stone* or
*Cantor family* of entrances may lead instead to copies of an old model, one per point of the
space, the whole values again forming a locally constant section. Older records call
extensionalist sinks *terminals* or *leaves*.
:::

::: definition {#words-and-coefficients}
title: free words, coefficients and observations
---
Many one-object models decorate each arrow with a *word* in a free monoid on some alphabet,
composition concatenating words (the later arrow's word prepended). Since transport along $h$
reindexes by $j\mapsto j\circ h$, an entity's transport along $h$ sees only the arrows whose word
ends in $h$'s word: free words make an entity's behaviour at different "suffixes" independent, and a
*final-letter sector*, the arrows whose word ends in a given letter, can carry prescribed extensions.
An arrow may also carry a *coefficient*, a map, partial injection or other function on an index
set $I$ of *index points* (older records: *sites*), composed by composing functions, and further
*observations* such as a rank tag (a number composed by minimum). An index point is *live* for a
partial-injection coefficient when the coefficient is defined there. A coefficient may move the
individuals or leave them fixed.
:::

::: definition {#pins-and-supports}
title: pins and supports
---
In coefficient models, a *pin* of an entity is a set $N$ of index points such that the entity's
extensions at two arrows agree whenever the arrows' words and observations agree and their coefficients
agree on $N$; the domains hold the entities with a pin of the allowed size (finite, or of size at
most $\kappa$). This is [[pinning]] with the coefficients as the arrows' action. A *support*
in the group-theoretic sense ([[external-support]], and the finite supports of symmetric models)
is a set fixed pointwise by a subgroup that fixes the entity; older records sometimes say
"support" for a pin as well.
:::

::: definition {#reduced-returns}
title: reduced powers and germs
---
Some constructions give a root entity a sequence of whole values, one for each of a family of
entrances, and identify two sequences when they agree except on a set in an ideal (or outside a
set in an ultrafilter): the entity's coordinate is the *germ* of the sequence, its class in the
*reduced power* (the *ultrapower*, for an ultrafilter). A return from the entrances' targets then
lands in that reduced power. A *principal* entrance reads one coordinate of the sequence exactly
(the case of the trivial ideal). An *excursion* is a further entrance, typically a forcing step,
whose target keeps the entire root entity and returns to it. A *diagonal* entity of an ultrapower
is the image of a ground entity under the diagonal embedding. In other records, a *germ at a world* is the Boolean-algebra germ,
an element modulo agreement below some member of the world's ultrafilter.
:::

::: definition {#gluing}
title: glued constants
---
To make a model of Logical Necessity or Possibility+, the constants of Σ can be *glued*: chosen
interpretations, one for each consistent description to be made possible, are placed on
disjoint sets of arrows (final-letter sectors of free words, or index points outside every
pin), so that each is realized at some world while every constant still denotes an admitted
entity. A *named witness* is such a chosen interpretation. How Σ is interpreted is a
comparatively shallow choice, so glued models are grouped with the models whose domains they
share.
:::

::: definition {#descriptors-and-traces}
title: descriptors and traces
---
A *descriptor* is a closed term of an old model's language. Its *trace* is what it denotes
throughout that model's old points; a root whose old coordinates are restricted to traces of
descriptors has only the old entities the old model can define.
:::

::: definition {#markers-and-doublets}
title: markers, doublets, scalars
---
A *marker* is a distinguished individual that arrows must fix (or send into the ordinary
individuals, according to the construction). A *doublet* is a two-element block of individuals
or index points, as in Dorr's paired-individuals models; a *collapse* sends it to one point.
*Scalars* are entities of type $t$, especially in one-object models, where they are the sets of
arrows, and the *scalar algebra* is the Boolean algebra of propositions.
:::
