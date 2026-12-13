# Mathematical notes on Relational Choice in C

[Research report](../README.md) · [Conjecture page](https://zacharygoodsell.com/logical-maps/classicism/#result/relational-choice-r-implies-transversal-choice-r) · [Lean files](../lean/) · [Check counts](../checks.tsv)

For the main lines of argument see [local transversals](protected-classes.md), [the full-table obstruction](ground-tables.md), [the reduction to three colors](shift-truths.md) and [countable joins](parity-joins.md).

The 120 notes are listed by filename. The last column links to Lean modules explicitly named in each note. A module may verify only part of an argument. The [report](../README.md) explains the hypotheses and the scope of the formal checks.

| Note | Subject | Lean files named in the text |
|---|---|---|
| [all-heights](all-heights.md) | Every target height in the universal forest | [NoLanding](../lean/NoLanding.lean), [RaiseCut](../lean/RaiseCut.lean), [UniformCuts](../lean/UniformCuts.lean) |
| [alternation](alternation.md) | No Vicinity forces arbitrary internal finite alternation | [Alternate](../lean/Alternate.lean) |
| [arrays](arrays.md) | Arrays and the Baire property of the truth filter | [ArrayRows](../lean/ArrayRows.lean) |
| [boundary-branching](boundary-branching.md) | Branching forced by a cofinal map at a moving boundary | [CellJoin](../lean/CellJoin.lean), [WideCofinal](../lean/WideCofinal.lean) |
| [boundary-point](boundary-point.md) | Adding a point at a missing join |  |
| [class-labels](class-labels.md) | Protecting labels for classes | [ClassLabels](../lean/ClassLabels.lean) |
| [closed-string-images](closed-string-images.md) | Closed sets and continuous maps from the bounded strings |  |
| [code-filters](code-filters.md) | A second proof of pressing down with prescribed cofinality | [CodeFilters](../lean/CodeFilters.lean), [OrderedCovers](../lean/OrderedCovers.lean) |
| [colored-fronts](colored-fronts.md) | Missing joins at every true guard in a model with TC |  |
| [countable-gaps](countable-gaps.md) | Missing countable meets of truths |  |
| [countable-guards](countable-guards.md) | Countable guard refinements and external coding by reals |  |
| [current-height](current-height.md) | Current initial segments with a first missing join | [AtomicJoin](../lean/AtomicJoin.lean), [BranchJoin](../lean/BranchJoin.lean), [BranchTower](../lean/BranchTower.lean), [Contract](../lean/Contract.lean), [CurrentHeight](../lean/CurrentHeight.lean), [CurrentRegular](../lean/CurrentRegular.lean), [Eventual](../lean/Eventual.lean), [JoinDomain](../lean/JoinDomain.lean), [JointMono](../lean/JointMono.lean), [RankGrowth](../lean/RankGrowth.lean), [RankPull](../lean/RankPull.lean), [ReadRank](../lean/ReadRank.lean), [Residual](../lean/Residual.lean), [Segments](../lean/Segments.lean), [TailRank](../lean/TailRank.lean) |
| [cut-intervals](cut-intervals.md) | Large ordered intervals inside a single class of equal current cuts | [CutSwitch](../lean/CutSwitch.lean), [WideBand](../lean/WideBand.lean) |
| [cut-tables](cut-tables.md) | One binary relation sees the bounded loop | [CutTable](../lean/CutTable.lean) |
| [deciding-fields](deciding-fields.md) | A dichotomy for the truth algebra | [DecideFields](../lean/DecideFields.lean) |
| [dense-branch](dense-branch.md) | A persistent branch from the dense test | [DenseBranch](../lean/DenseBranch.lean), [DensePress](../lean/DensePress.lean) |
| [dense-constant](dense-constant.md) | A constant regular cardinal on the old conditions | [DenseRestriction](../lean/DenseRestriction.lean) |
| [dense-heights](dense-heights.md) | A single target height for all the false regions | [DenseHeight](../lean/DenseHeight.lean), [MaskClosure](../lean/MaskClosure.lean), [PinnedHeight](../lean/PinnedHeight.lean), [TupleHeight](../lean/TupleHeight.lean) |
| [dense-induction](dense-induction.md) | Which induction is valid on the earlier elements? | [DenseAcc](../lean/DenseAcc.lean) |
| [dense-powers](dense-powers.md) | Dense persistence and the current height at an atom | [CutLanding](../lean/CutLanding.lean), [CutTest](../lean/CutTest.lean), [Decode](../lean/Decode.lean), [DenseParts](../lean/DenseParts.lean) |
| [dense-uniformity](dense-uniformity.md) | Uniformity on dense sets of points and an order in the earlier structure | [BranchLabel](../lean/BranchLabel.lean) |
| [directed-cuts](directed-cuts.md) | A fixed order with a moving well-founded part |  |
| [earlier-elements](earlier-elements.md) | Regular predicates on the earlier elements | [AmbientGap](../lean/AmbientGap.lean), [RegularNames](../lean/RegularNames.lean) |
| [elementary-guards](elementary-guards.md) | An elementary submodel under one truth and a failure within one type | [FailedCell](../lean/FailedCell.lean), [FinPower](../lean/FinPower.lean), [FiniteGuard](../lean/FiniteGuard.lean), [HullGuard](../lean/HullGuard.lean) |
| [elementary-splits](elementary-splits.md) | Elementary transport on two sides of a split | [Protection](../lean/Protection.lean) |
| [event-order](event-order.md) | Long chains of possible events | [EventOrder](../lean/EventOrder.lean) |
| [eventual-model](eventual-model.md) | An eventual model interpreted at the source |  |
| [exact-ranks](exact-ranks.md) | Exact ranks, events and a Boolean quotient | [ChangeRank](../lean/ChangeRank.lean), [EntryGuards](../lean/EntryGuards.lean), [ExactRank](../lean/ExactRank.lean), [FiniteSignals](../lean/FiniteSignals.lean), [LocalRank](../lean/LocalRank.lean), [RankCodes](../lean/RankCodes.lean), [RankEvents](../lean/RankEvents.lean) |
| [extend-guard](extend-guard.md) | Moving the first failure of modal induction | [ExtendGuard](../lean/ExtendGuard.lean), [TowerRec](../lean/TowerRec.lean) |
| [false-regions](false-regions.md) | Failure requires large predicate spaces on false regions | [EmptyFailure](../lean/EmptyFailure.lean), [FalseRegion](../lean/FalseRegion.lean), [LostPiece](../lean/LostPiece.lean), [OpenCone](../lean/OpenCone.lean), [Reaching](../lean/Reaching.lean), [RegionDensity](../lean/RegionDensity.lean) |
| [finite-chains](finite-chains.md) | Finite chains in which a fixed order becomes well-founded |  |
| [finite-covers](finite-covers.md) | Finite covers of the earlier elements | [FinOrder](../lean/FinOrder.lean), [FinPower](../lean/FinPower.lean), [FinSettle](../lean/FinSettle.lean) |
| [finite-range](finite-range.md) | Finite range or a congruence failure, without Barcan | [FirstEvent](../lean/FirstEvent.lean), [RankCodes](../lean/RankCodes.lean) |
| [first-failure-blocks](first-failure-blocks.md) | First failures, long blocks and the Boolean algebra of tails | [FailureBlocks](../lean/FailureBlocks.lean), [TailBits](../lean/TailBits.lean) |
| [fixed-fields](fixed-fields.md) | Elementary extensions preserving every old well-ordered field | [FreshValue](../lean/FreshValue.lean), [GuardSize](../lean/GuardSize.lean), [PositiveType](../lean/PositiveType.lean) |
| [forced-order](forced-order.md) | The forced order below a cut |  |
| [fragment-labels](fragment-labels.md) | Labels on small classes | [FragmentLabels](../lean/FragmentLabels.lean) |
| [frequent](frequent.md) | Recurring selector outputs and the least size of a wide family | [Frequent](../lean/Frequent.lean), [NarrowPieces](../lean/NarrowPieces.lean) |
| [fronts](fronts.md) | An infinite model with a fixed order and a strictly growing well-founded part |  |
| [generic-ranks](generic-ranks.md) | When is an earlier set visible in a generic quotient? | [Decode](../lean/Decode.lean) |
| [generic-shifts](generic-shifts.md) | Generic evaluation inside a shift diagram | [GenericStep](../lean/GenericStep.lean) |
| [ground-tables](ground-tables.md) | What happens to full ground function spaces under a change of semantics |  |
| [guard-comparison](guard-comparison.md) | Comparing guard heights | [Glue](../lean/Glue.lean), [GuardCompare](../lean/GuardCompare.lean) |
| [guarded-orders](guarded-orders.md) | A fixed guard for all heights and descent on false regions | [Bisim](../lean/Bisim.lean), [Latent](../lean/Latent.lean), [NoLanding](../lean/NoLanding.lean), [OrderGerms](../lean/OrderGerms.lean), [PersistentOrder](../lean/PersistentOrder.lean) |
| [homogeneous-diagram](homogeneous-diagram.md) | A homogeneous diagram forced by any separation |  |
| [image-classes](image-classes.md) | When an image class escapes all the old names | [FiniteLift](../lean/FiniteLift.lean) |
| [incompatible-ideals](incompatible-ideals.md) | Reduction to families of incompatible ideals on the truth basis | [ClassProfiles](../lean/ClassProfiles.lean), [ClosedIdeals](../lean/ClosedIdeals.lean), [ManyLevels](../lean/ManyLevels.lean) |
| [incompatible-layers](incompatible-layers.md) | Decomposing an admitted field of old elements by incompatible truth values |  |
| [indexed-trees](indexed-trees.md) | Indexed trees of choices and a comparison obstruction | [ClosedTrees](../lean/ClosedTrees.lean), [CrossCodes](../lean/CrossCodes.lean), [Crowns](../lean/Crowns.lean), [CurrentRegular](../lean/CurrentRegular.lean), [FixedTrees](../lean/FixedTrees.lean), [Fold](../lean/Fold.lean), [ListLift](../lean/ListLift.lean), [OrderCopies](../lean/OrderCopies.lean), [PredChoice](../lean/PredChoice.lean), [Recover](../lean/Recover.lean), [SetChoices](../lean/SetChoices.lean), [TreeChoice](../lean/TreeChoice.lean) |
| [interval-fronts](interval-fronts.md) | A model combining Barcan, eventual decisions and growth under every guard |  |
| [joint-lists](joint-lists.md) | Generic commitments on finite lists | [ChoiceLayers](../lean/ChoiceLayers.lean), [DecisionTasks](../lean/DecisionTasks.lean), [FiniteRows](../lean/FiniteRows.lean), [FiniteTasks](../lean/FiniteTasks.lean), [Freeze](../lean/Freeze.lean), [FrozenLists](../lean/FrozenLists.lean), [ListCodes](../lean/ListCodes.lean), [OrbitMasks](../lean/OrbitMasks.lean) |
| [local-shift](local-shift.md) | A shift confined to a false interval | [LocalShift](../lean/LocalShift.lean), [PathColor](../lean/PathColor.lean) |
| [many-identities](many-identities.md) | A cofinal family of possible identities | [DensePress](../lean/DensePress.lean), [ManyValues](../lean/ManyValues.lean), [RegularSup](../lean/RegularSup.lean) |
| [master-test](master-test.md) | Detecting earlier elements by a single condition |  |
| [maximum-height](maximum-height.md) | Regularity and a persistent presentation of the maximum height | [MaximumHeight](../lean/MaximumHeight.lean) |
| [missing-corner](missing-corner.md) | A missing corner rules out relative Barcan at propositions | [AxisTest](../lean/AxisTest.lean), [MissingCorner](../lean/MissingCorner.lean) |
| [missing-open](missing-open.md) | Earlier events with no supremum in every true region | [LiveSteps](../lean/LiveSteps.lean), [MissingOpen](../lean/MissingOpen.lean), [PartialSteps](../lean/PartialSteps.lean) |
| [modal-compression](modal-compression.md) | A fixed type for all modally accessible lengths | [Compression](../lean/Compression.lean), [ModalSum](../lean/ModalSum.lean) |
| [modal-ramsey](modal-ramsey.md) | Ramsey thinning that preserves modal progress | [DecideRows](../lean/DecideRows.lean), [FinHist](../lean/FinHist.lean), [NoDescent](../lean/NoDescent.lean), [StoreRows](../lean/StoreRows.lean) |
| [modal-recursion](modal-recursion.md) | Recursion along modal predecessor relations in C | [FutureRec](../lean/FutureRec.lean) |
| [moving-boundary](moving-boundary.md) | The first new position and elementary initial segments | [CriticalCut](../lean/CriticalCut.lean), [SlidingRank](../lean/SlidingRank.lean) |
| [moving-guards](moving-guards.md) | Modal recursion with a guard at each argument | [GuardRec](../lean/GuardRec.lean), [RecColors](../lean/RecColors.lean) |
| [narrow-rows](narrow-rows.md) | Coding rows on a narrow index set | [Rivals](../lean/Rivals.lean), [RowImages](../lean/RowImages.lean) |
| [natural-cuts](natural-cuts.md) | The two number systems in the generic pair |  |
| [no-long-order](no-long-order.md) | When no well-order is long enough |  |
| [normalizers](normalizers.md) | A symmetry obstruction using normalizers and actual truth |  |
| [ordered-pair](ordered-pair.md) | The pair consisting of the current model and the earlier algebra |  |
| [ordinal-bounds](ordinal-bounds.md) | Bounds on the truths missed by long orders |  |
| [output-blocks](output-blocks.md) | Iterating all possible selector outputs | [CoverLift](../lean/CoverLift.lean), [CurrentRec](../lean/CurrentRec.lean), [LexOrder](../lean/LexOrder.lean), [LongWords](../lean/LongWords.lean), [Lookup](../lean/Lookup.lean), [NoBound](../lean/NoBound.lean), [OrderedCovers](../lean/OrderedCovers.lean), [OutputBlocks](../lean/OutputBlocks.lean), [SetChoices](../lean/SetChoices.lean), [SliceLift](../lean/SliceLift.lean), [Unavoidable](../lean/Unavoidable.lean) |
| [paired-transports](paired-transports.md) | A missing join seen from two transports |  |
| [parity-joins](parity-joins.md) | Parity of the first failed assertion | [ParityGuard](../lean/ParityGuard.lean), [RangeChoice](../lean/RangeChoice.lean) |
| [patching-classes](patching-classes.md) | Patching protected classes on incompatible conditions | [MixJoin](../lean/MixJoin.lean), [PatchJoin](../lean/PatchJoin.lean), [TruthBasis](../lean/TruthBasis.lean) |
| [perfect-types](perfect-types.md) | Eventual agreement on types over a countable model | [TwinFields](../lean/TwinFields.lean) |
| [persistent-chain](persistent-chain.md) | Persistent chains and Relational Choice in C |  |
| [position-values](position-values.md) | Values on subsets of an order without a first new position | [DenseExact](../lean/DenseExact.lean), [GapValues](../lean/GapValues.lean), [PresentLift](../lean/PresentLift.lean) |
| [position-windows](position-windows.md) | Guarded initial segments of the comparison of lengths | [OrderReach](../lean/OrderReach.lean), [PositionReach](../lean/PositionReach.lean), [PositionWindow](../lean/PositionWindow.lean), [StrongReach](../lean/StrongReach.lean), [WindowRec](../lean/WindowRec.lean) |
| [possible-strings](possible-strings.md) | Strings on a bounded interval of possible positions | [EntryGuards](../lean/EntryGuards.lean), [FirstBit](../lean/FirstBit.lean), [PrefixBound](../lean/PrefixBound.lean), [StringLift](../lean/StringLift.lean) |
| [pressing-down](pressing-down.md) | Pressing down on the comparison of lengths |  |
| [product-levels](product-levels.md) | Ranks of local well-orders |  |
| [profile-cells](profile-cells.md) | Choice of test profiles on a well-order | [Blocks](../lean/Blocks.lean), [FragmentLabels](../lean/FragmentLabels.lean), [ProfileCell](../lean/ProfileCell.lean), [ProfileDC](../lean/ProfileDC.lean), [ProfileLabels](../lean/ProfileLabels.lean), [Thinning](../lean/Thinning.lean) |
| [profiles](profiles.md) | An S4 algebra with countably directed truths and bounded well-orderable subsystems |  |
| [proper-guard-cut](proper-guard-cut.md) | A proper cut of labels, even for persistent well-orders |  |
| [protected-classes](protected-classes.md) | Protection of equivalent pairs, and a basis of truths | [DownSets](../lean/DownSets.lean), [FieldSplit](../lean/FieldSplit.lean), [GuardClique](../lean/GuardClique.lean), [OpenClass](../lean/OpenClass.lean), [Protected](../lean/Protected.lean), [TruthBasis](../lean/TruthBasis.lean) |
| [quotient-cover](quotient-cover.md) | Old representatives and modal coverage | [FlatCover](../lean/FlatCover.lean), [QuotientCover](../lean/QuotientCover.lean) |
| [rank-jumps](rank-jumps.md) | What must change at a jump in the natural numbers | [RunCount](../lean/RunCount.lean) |
| [ranked-blocks](ranked-blocks.md) | Recursing on positions without choosing representatives | [EmptyPairs](../lean/EmptyPairs.lean), [QuotientBlocks](../lean/QuotientBlocks.lean) |
| [recognized-positions](recognized-positions.md) | A well-order of positions recognized on a false condition |  |
| [regular-cut](regular-cut.md) | A regular uncountable cut forced by a failure of Transversal Choice | [RegularCut](../lean/RegularCut.lean), [SetChoices](../lean/SetChoices.lean) |
| [regular-measures](regular-measures.md) | The first cut failing dense inextensibility | [DenseLevels](../lean/DenseLevels.lean), [RegularSup](../lean/RegularSup.lean) |
| [remote-towers](remote-towers.md) | Well-orders on possible active conditions | [PersistentChain](../lean/PersistentChain.lean) |
| [reordering-and-cofinality](reordering-and-cofinality.md) | Reordering dependent choice and an ordinal obstruction | [Blocks](../lean/Blocks.lean), [FutureRec](../lean/FutureRec.lean) |
| [repeated-tests](repeated-tests.md) | Reproducing a test at every stage | [Plateau](../lean/Plateau.lean), [SharedMasks](../lean/SharedMasks.lean), [Sweep](../lean/Sweep.lean) |
| [resolving-cuts](resolving-cuts.md) | Detecting the second uniformity test by subbranches | [CutTest](../lean/CutTest.lean), [LooseBranch](../lean/LooseBranch.lean) |
| [restored-generators](restored-generators.md) | A C action restoring the missing generators |  |
| [restricting-common](restricting-common.md) | Restricting the common order |  |
| [sample-masks](sample-masks.md) | Coding a predicate on one class and a local Cantor argument | [GateWords](../lean/GateWords.lean), [LocalMask](../lean/LocalMask.lean), [MaskBasis](../lean/MaskBasis.lean), [MaskTest](../lean/MaskTest.lean), [SetChoices](../lean/SetChoices.lean), [Support](../lean/Support.lean) |
| [settled-parts](settled-parts.md) | Power fields decided on their current inputs | [PowerProxy](../lean/PowerProxy.lean), [SettledParts](../lean/SettledParts.lean) |
| [settling-tests](settling-tests.md) | Preserving predicted truths during descent | [CofinalPart](../lean/CofinalPart.lean), [HeightBasis](../lean/HeightBasis.lean), [SettledField](../lean/SettledField.lean) |
| [shared-cardinal](shared-cardinal.md) | A regular cardinal in the earlier structure |  |
| [shift-truths](shift-truths.md) | From an unrepresented equivalence to shifts of truths | [PathColor](../lean/PathColor.lean), [PathLabels](../lean/PathLabels.lean), [ShiftMask](../lean/ShiftMask.lean) |
| [signed-tests](signed-tests.md) | New subsets force a descending family of recurrent truths | [SignCover](../lean/SignCover.lean), [SignMeet](../lean/SignMeet.lean) |
| [simultaneous-histories](simultaneous-histories.md) | Exact histories in the simultaneous tower | [PersistentChain](../lean/PersistentChain.lean), [Simultaneous](../lean/Simultaneous.lean), [StageLabels](../lean/StageLabels.lean) |
| [simultaneous](simultaneous.md) | A single tower for a whole type | [PersistentChain](../lean/PersistentChain.lean), [Simultaneous](../lean/Simultaneous.lean) |
| [split-ranks](split-ranks.md) | Separation ranks on the array | [GuardDistance](../lean/GuardDistance.lean) |
| [stabilizers](stabilizers.md) | An obstruction from stabilizers at a single argument type |  |
| [switches](switches.md) | Coextension under transport and a criterion for Vicinity | [Switches](../lean/Switches.lean) |
| [terminal-positions](terminal-positions.md) | Exact positions in a model with countable reductions |  |
| [tight-shifts](tight-shifts.md) | Characterizing transversal choice by a single automorphism | [FinPower](../lean/FinPower.lean), [Protected](../lean/Protected.lean) |
| [trace-cardinal](trace-cardinal.md) | A cardinal bound for all well-orders on sets with joins | [CutBound](../lean/CutBound.lean) |
| [trace-distributivity](trace-distributivity.md) | Distributivity in the trace and choice for fields with joins |  |
| [trace-histories](trace-histories.md) | The simultaneous construction in the earlier structure |  |
| [truth-tests](truth-tests.md) | Truth-value tests and a Boolean-valued model | [NameTests](../lean/NameTests.lean), [TestJoins](../lean/TestJoins.lean) |
| [two-representatives](two-representatives.md) | Changing one choice graph at the original failed type | [Collision](../lean/Collision.lean), [FutureRec](../lean/FutureRec.lean), [OrderCopies](../lean/OrderCopies.lean), [SameChoice](../lean/SameChoice.lean) |
| [unary-splitting](unary-splitting.md) | Splitting coextensive properties while retaining unary tests | [FinClique](../lean/FinClique.lean), [FinHist](../lean/FinHist.lean), [FinOrder](../lean/FinOrder.lean), [FinPower](../lean/FinPower.lean), [Palette](../lean/Palette.lean), [SplitFailure](../lean/SplitFailure.lean), [SplitPairs](../lean/SplitPairs.lean), [SplitSigns](../lean/SplitSigns.lean), [SwitchGuard](../lean/SwitchGuard.lean), [Switches](../lean/Switches.lean) |
| [universal-forest](universal-forest.md) | One fixed type for all persistent modally accessible well-orders | [Bisim](../lean/Bisim.lean), [BranchCore](../lean/BranchCore.lean), [BranchEnd](../lean/BranchEnd.lean), [Compression](../lean/Compression.lean), [ExtendGuard](../lean/ExtendGuard.lean), [Forest](../lean/Forest.lean), [FutureRec](../lean/FutureRec.lean) |
| [universal-height](universal-height.md) | A selector-independent ordinal at each active guard | [Heights](../lean/Heights.lean), [UniversalHeight](../lean/UniversalHeight.lean) |
| [variable-omission](variable-omission.md) | A first omission need not be the image of a fixed argument | [CriticalCut](../lean/CriticalCut.lean), [VariableCut](../lean/VariableCut.lean) |
| [varying-blocks](varying-blocks.md) | Separate restrictions need not have a common refinement | [Bisim](../lean/Bisim.lean), [FutureRec](../lean/FutureRec.lean) |
| [visibility](visibility.md) | Uniform visibility of regions and the ordinal alternative | [OldGuard](../lean/OldGuard.lean), [RankCells](../lean/RankCells.lean), [Visibility](../lean/Visibility.lean) |
| [well-order-tower](well-order-tower.md) | A tower independent of the failed equivalence relation | [TowerRec](../lean/TowerRec.lean) |
