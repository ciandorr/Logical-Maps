import ShiftMask
namespace Classicism.ParityGuard
open FutureRec Blocks MaskTest PersistentChain Heights TestJoins ShiftMask
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
variable (A : D ι) (q : ι → D ι) (P H : ι → D Prop) (E : D ι)
def earlier (i : ι) (p : Prop) := ∀ j, A j → q j i → ∀ u, P j u → later p u
def cuts := ∀ i, A i → ∃ p, H i p ∧ earlier A q P i p ∧
    ∀ r, earlier A q P i r → later r p
def cellAt (i : ι) (d : Prop) :=
    ∃ p u, H i p ∧ P i u ∧ d = (p ∧ ¬u)
def misses (r : Prop) := ∀ i, A i → ∀ d, cellAt P H i d → later r (¬d)
def bound (r : Prop) := ∀ i, A i → ∀ u, P i u → later r u
def direction (X Y : D Prop) :=
    ∀ i, A i → ∀ d, cellAt P H i d → (E i → X d) ∧ (¬E i → Y d)
theorem step (r p u : Prop) (h : later r p) (b : later r (¬(p ∧ ¬u))) :
    later r u := by
  have v : p → ¬(p ∧ ¬u) → u := by
    intro a d
    em_cases w : u
    · exact w
    · exact False.elim (d ⟨a,w⟩)
  exact mpG (mpG (carry (nec% v)) h) b
theorem lowerOfMiss (o : internalWF q A) (c : cuts A q P H)
    (r : Prop) (h : misses A P H r) : bound A P r := by
  apply o (fun i => ∀ u, P i u → later r u)
  intro i a l u f
  obtain ⟨p,d,_,m⟩ := c i a
  exact step r p u (m r (fun j _ v => l j v)) (h i a _ ⟨p,u,d,f,rfl⟩)
theorem missOfLower (r : Prop) (h : bound A P r) : misses A P H r := by
  rintro i a _ ⟨p,u,_,k,rfl⟩
  exact mpG (carry (nec% (show u → ¬(p ∧ ¬u) from fun m v => v.2 m))) (h i a u k)
variable (X Y X' Y' : D Prop) (p e f : Prop)
def colors := (∀ d, X d → later d e) ∧ ∀ d, Y d → later d (¬e)
def linked (W F : D Prop) := ∀ d, W d → later (p ∧ d) False ∨ ∃ u, F u ∧ later (p ∧ d) u
def alternates := linked p X Y' ∧ linked p Y X'
def test := p ∧ (e ↔ f)
theorem avoid (h : colors X Y e) (k : colors X' Y' f)
    (l : alternates X Y X' Y' p) (d : Prop) (b : X d ∨ Y d) :
    later (test p e f) (¬d) := by
  have v : later (test p e f ∧ d) (p ∧ d) :=
    nec% (show test p e f ∧ d → p ∧ d from fun a => ⟨a.1.1,a.2⟩)
  have a : later (test p e f ∧ d) (e ↔ f) :=
    nec% (show test p e f ∧ d → (e ↔ f) from fun t => t.1.2)
  have m : later (test p e f ∧ d) d :=
    nec% (show test p e f ∧ d → d from And.right)
  have y : later (test p e f ∧ d) False := by
    rcases b with t|t
    · rcases l.1 d t with w|⟨u,z,w⟩
      · exact bTrans v w
      have u' := bTrans (bTrans v w) (k.2 u z)
      have e' := bTrans m (h.1 d t)
      exact mpG (mpG (mpG (carry (nec% (show (e ↔ f) → e → ¬f → False
        from fun i j n => n (i.mp j)))) a) e') u'
    · rcases l.2 d t with w|⟨u,z,w⟩
      · exact bTrans v w
      have u' := bTrans (bTrans v w) (k.1 u z)
      have e' := bTrans m (h.2 d t)
      exact mpG (mpG (mpG (carry (nec% (show (e ↔ f) → ¬e → f → False
        from fun i j n => j (i.mpr n)))) a) e') u'
  exact modal_K _ _ (nec% (show (test p e f ∧ d → False) → test p e f → ¬d
    from fun k' t w => k' ⟨t,w⟩)) y

theorem signForces (o : internalWF q A) (c : cuts A q P H)
    (s : direction A P H E X Y) (h : colors X Y e) (k : colors X' Y' f)
    (l : alternates X Y X' Y' p) (t : p) (w : e ↔ f) :
    ∃ r, r ∧ bound A P r := by
  refine ⟨test p e f,⟨t,w⟩,lowerOfMiss A q P H o c _ ?_⟩
  intro i a d m
  apply avoid X Y X' Y' p e f h k l d
  em_cases u : E i
  · exact Or.inl ((s i a d m).1 u)
  · exact Or.inr ((s i a d m).2 u)
def lub (V : D Prop) (r : Prop) :=
  (∀ z, V z → later z r) ∧ ∀ u, (∀ z, V z → later z u) → later r u
def apart := ∀ z w, X z → Y w → later z (¬w)
theorem byJoin (a : apart X Y) (r : lub X e) : colors X Y e := by
  refine ⟨r.1,?_⟩
  intro u d
  exact modal_K _ _ (nec% (show (e → ¬u) → u → ¬e from fun h t w => h w t))
    (r.2 (¬u) (fun z h => a z u h d))

#classicism_check step lowerOfMiss missOfLower avoid signForces byJoin
#classicism_types step lowerOfMiss missOfLower avoid signForces byJoin
end Classicism.ParityGuard
