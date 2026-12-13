import SplitPairs
namespace Classicism.SplitFailure
open FinHist FinPower Switches SwitchGuard SplitPairs FailedCell PersistentChain
set_option linter.unusedSectionVars false
variable {σ τ : Type} [Ty σ] [Ty τ]
theorem equiv : equivR (coex (σ := σ)) :=
  ⟨fun _ _ => Iff.rfl,SplitPairs.flip,link⟩
def allX (σ : Type) : Pred (Item σ) := fun _ => True
def covers (A : Pred (Item σ)) := ∃ T, single coex T ∧ ∀ x, A x → meets coex T x
theorem finiteCover (F : Pred (Item σ)) (f : small F) : covers F := by
  let G := fun x y : Item σ => y = x
  have h : ∀ x, F x → inside (allX σ) (G x) ∧ good coex (G x) := by
    intro x _
    exact ⟨fun _ _ => trivial,G x,fun _ _ a b _ => a.trans b.symm,
      fun _ t => t,fun y u => ⟨y,u,equiv.1 y⟩⟩
  obtain ⟨T,s,_,m⟩ := finiteTogether coex (allX σ) G f equiv h
  exact ⟨T,s,fun x b => m x b x rfl⟩
theorem liftMeets (T : Pred (Item σ)) (x y : Item σ)
    (e : coex y x) (u : meets coex T y) : meets coex T x := by
  obtain ⟨a,t,v⟩ := u
  exact ⟨a,t,link _ _ _ v e⟩
def sat (A : Pred (Item σ)) (x : Item σ) := meets coex A x
theorem satGood (A : Pred (Item σ)) (k : covers A) : good coex (sat A) := by
  obtain ⟨T,s,m⟩ := k
  refine ⟨fun x => T x ∧ sat A x,fun x y a b => s x y a.1 b.1,fun _ t => t.2,?_⟩
  rintro x ⟨a,b,e⟩
  obtain ⟨y,t,v⟩ := m a b
  exact ⟨y,⟨t,a,b,SplitPairs.flip _ _ v⟩,link _ _ _ v e⟩

variable (p : Prop) (L : τ → Pred (Item σ)) (C : Pred τ)
def entry (c : τ) (y : Item σ) := L c y ∧ ∃ z, coex z y ∧ L c z ∧ goal p L c y z

theorem noCover (k : ¬TCFor (coex (σ := σ))) (f : small C) (j : missed (bad p L C)) :
    ∃ c, C c ∧ ¬covers (entry p L c) := by
  em_cases h : ∃ c, C c ∧ ¬covers (entry p L c)
  · exact h
  apply False.elim
  apply k
  apply global _ equiv
  obtain ⟨F,t,g⟩ := j
  obtain ⟨T,s,v⟩ := finiteCover F t
  have w : ∀ c, C c → inside (allX σ) (sat (entry p L c)) ∧ good coex (sat (entry p L c)) := by
    intro c u
    refine ⟨fun _ _ => trivial,satGood _ ?_⟩
    em_cases l : covers (entry p L c)
    · exact l
    exact False.elim (h ⟨c,u,l⟩)
  obtain ⟨U,a,_,b⟩ := finiteTogether coex _ _ f equiv w
  refine ⟨priority coex T U,mergeSingle _ equiv _ _ s a,fun _ _ => trivial,?_⟩
  intro x _
  apply meetsBoth _ equiv
  em_cases q : success p L C x
  · obtain ⟨c,y,z,i,d,e,l,r,o⟩ := q
    exact Or.inr (b c i x ⟨y,⟨l,z,link _ _ _ e (SplitPairs.flip _ _ d),r,o⟩,d⟩)
  · obtain ⟨y,l,d⟩ := g x q
    exact Or.inl (liftMeets _ _ _ (SplitPairs.flip _ _ d) (v y l))

theorem symmetric (c : τ) (x y : Item σ) (u : goal p L c x y) : goal p L c y x :=
  dia_mono _ _ (nec% (show colorPair p L c x y → colorPair p L c y x from fun k =>
    ⟨k.1,fun t => k.2.1 (SplitPairs.flip _ _ t),k.2.2.2,k.2.2.1⟩)) u
theorem both (c : τ) (x : Item σ) (u : entry p L c x) :
    L c x ∧ ∃ y, entry p L c y ∧ coex y x ∧ goal p L c x y := by
  obtain ⟨l,y,e,r,o⟩ := u
  exact ⟨l,y,⟨r,x,SplitPairs.flip _ _ e,l,symmetric p L c x y o⟩,e,o⟩
theorem failedPairs (n : ¬vicinity) (v : p) (f : small C) (u : ∀ x, ∃ c, C c ∧ L c x)
    (k : ¬TCFor (coex (σ := σ))) :
    ∃ c D, C c ∧ ¬covers D ∧
      ∀ x, D x → L c x ∧ ∃ y, D y ∧ coex y x ∧ goal p L c x y := by
  obtain ⟨c,w,t⟩ := noCover p L C k f (splitPairs p L C n v f u)
  exact ⟨c,_,w,t,both p L c⟩

#classicism_check equiv finiteCover liftMeets satGood noCover symmetric both failedPairs
#classicism_types equiv finiteCover liftMeets satGood noCover symmetric both failedPairs
end Classicism.SplitFailure
