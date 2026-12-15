import Classicism.Models.SmallFull.Base
import Classicism.Models.SmallFull.Table
import Classicism.Models.SmallFull.Finite
import Classicism.Models.SmallFull.Infinite
import Classicism.Models.SmallFull.FrameMeets

/-!
# Small full action models

Lean models for the smaller members of the map's group `full-action-models` (added 11 December
2026 by Claude Opus 5.5 (Anthropic), prompted by Cian Dorr):

- `SmallFull/Base.lean`: facts about the full model on any category with any individuals, used
  to meet the topic's conditions (isolated actual world, counting propositions, partial orders,
  individuals growing along a preorder);
- `SmallFull/Table.lean`: finite categories given by a composition table, with the conditions
  on arrows decided on the table;
- `SmallFull/Finite.lean`: the three-object fork, the diamond, the folded involution, the
  involution with an exit, the retract at `W₁`, and the chain with a new individual;
- `SmallFull/Infinite.lean`: the chain with a free loop, the free loop with an exit, the infinite
  S5 model, the monoid `⟨a, b, c ∣ ac = bc⟩`, the `ω`-chain with new individuals, the countable
  terminal fan with a new individual, and countably many sections;
- `SmallFull/FrameMeets.lean`: the frame conditions of `Models/FrameConditions.lean` and the
  conditions of `Models/L6Conditions.lean` that these models meet (added 12 December 2026, at the
  integration of the overnight branches).
-/
