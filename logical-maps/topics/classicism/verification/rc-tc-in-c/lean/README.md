# Lean files for Relational Choice and Transversal Choice in C

[Conjecture](https://zacharygoodsell.com/logical-maps/classicism/#result/relational-choice-r-implies-transversal-choice-r) · [Research report](../README.md) · [Mathematical notes](../notes/README.md) · [Module inventory](../checks.tsv)

These files check individual lemmas. The implication from unboxed RC to TC remains open. Each file ends with `#classicism_check` and `#classicism_types` commands for the declarations covered. The linked notes explain the hypotheses and identify steps outside Lean.

| Topic | Suggested entry points | Argument |
|---|---|---|
| Making the same choice on equivalent inputs | [Protected](Protected.lean), [TruthBasis](TruthBasis.lean) | [Guards and a well-ordered basis](../notes/protected-classes.md) |
| Building partial transversals | [PersistentChain](PersistentChain.lean), [FutureRec](FutureRec.lean) | [Persistent chains](../notes/persistent-chain.md) and [modal recursion](../notes/modal-recursion.md) |
| Comparing the lengths of well-orders | [Heights](Heights.lean), [UniversalHeight](UniversalHeight.lean) | [Universal height](../notes/universal-height.md) |
| Consequences for predicates supported on a false proposition | [FalseRegion](FalseRegion.lean), [OpenCone](OpenCone.lean) | [False regions](../notes/false-regions.md) |
| Reducing a failure of TC to a coloring question under extra hypotheses | [ProfileCell](ProfileCell.lean), [PathLabels](PathLabels.lean), [PathColor](PathColor.lean) | [Profiles](../notes/profile-cells.md) and [shifts](../notes/shift-truths.md) |
| First failures, countable joins and binary matrices | [ParityGuard](ParityGuard.lean), [RangeChoice](RangeChoice.lean) | [Parity and joins](../notes/parity-joins.md) |

## Running a check

From **this directory** in a checkout of Logical Maps, use Python 3.9 or newer and Lean 4.33.1.

```sh
cd ..
python3 check.py PersistentChain
```

Replace `PersistentChain` with another module name, or omit it for all 263 modules. The [script](../check.py) builds the imports it needs from the [Classicism library](../../../lean/Classicism/) and these files, using a temporary directory for compiled objects. See the [report](../README.md#7-what-was-checked-and-how-to-reproduce-it) for details.
