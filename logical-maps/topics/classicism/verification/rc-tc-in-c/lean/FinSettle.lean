import NoDescent
namespace Classicism.FinSettle
open FinHist Heights DenseAcc NoDescent
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι]
def tests (f : ι → Prop) (T : Pred ι) (p : Prop) := ∃ x, T x ∧ p = f x
theorem emptyTests (f : ι → Prop) : tests f nilH = nilH := by
  apply intensionality
  exact nec% (show ∀ p, tests f nilH p ↔ nilH p from fun _ =>
    ⟨fun t => t.elim fun _ u => u.1,False.elim⟩)
theorem newTests (f : ι → Prop) (T : Pred ι) (a : ι) :
    tests f (addH T a) = addH (tests f T) (f a) := by
  apply intensionality
  exact nec% (show ∀ p, tests f (addH T a) p ↔ addH (tests f T) (f a) p from by
    intro p
    constructor
    · rintro ⟨x,(k|k),v⟩
      · exact Or.inl ⟨x,k,v⟩
      · rw [k] at v
        exact Or.inr v
    · rintro (⟨x,k,v⟩|v)
      · exact ⟨x,Or.inl k,v⟩
      · exact ⟨a,Or.inr rfl,v⟩)
theorem testStart (f : ι → Prop) : small (tests f nilH) := by
  rw [emptyTests]
  exact smallZero
theorem testStep (f : ι → Prop) (T : Pred ι) (a : ι) (h : small (tests f T)) :
    small (tests f (addH T a)) := by
  rw [newTests]
  exact smallAdd _ _ h
theorem testSmall (f : ι → Prop) {T : Pred ι} (t : small T) : small (tests f T) :=
  recH t (fun S => small (tests f S)) ⟨nec% (testStart f),nec% (testStep f)⟩

def neqCode (z : Pair ι ι) := ∃ x y, z = kv x y ∧ x ≠ y
theorem codeTest (x y : ι) : neqCode (kv x y) ↔ x ≠ y := by
  constructor
  · rintro ⟨a,b,v,k⟩
    obtain ⟨e,f⟩ := coords _ _ _ _ v
    rw [e,f]
    exact k
  · exact fun k => ⟨x,y,rfl,k⟩

variable (g : Prop)
theorem forbid (x y : ι) (e : x = y) : later g (¬neqCode (kv x y)) :=
  mpG (carry (nec% (show x = y → ¬neqCode (kv x y) from
    fun i j => (codeTest x y).mp j i))) (carry (necessity_of_identity _ _ e))
theorem locked (x y : ι) (u : g) (h : settled g (neqCode (kv x y))) (n : x ≠ y) :
    later g (x ≠ y) := by
  rcases h with k|k
  · exact False.elim (now u k ((codeTest x y).mpr n))
  · exact mpG (carry (nec% (show ¬later g (¬neqCode (kv x y)) → x ≠ y from
      fun t e => t (forbid g x y e)))) k
def family (H : Pred ι) := tests neqCode (cross H H)
theorem keys (H : Pred ι) (u : g) (k : allSet g (family H)) : rigidKeys g H :=
  fun x y p q => locked g x y u
    (k _ ⟨kv x y,⟨x,y,p,q,rfl⟩,rfl⟩)
theorem forever (H : Pred ι) (t : small H) (k : allSet g (family H)) :
    later g (rigidKeys g H) :=
  mpG (mpG (carry (nec% (keys g H))) (trueThere g))
    (stableAll g _ (testSmall _ (crossSmall t t)) k)
theorem lock (H : Pred ι) (t : small H) (u : g) :
    maybe g (later g (rigidKeys g H)) :=
  maybeMap g _ _ (mpG (carry (nec% (forever g H))) (carry (modal_four _ t)))
    (decideFinite g _ (testSmall _ (crossSmall t t)) u)

#classicism_check emptyTests newTests testStart testStep testSmall codeTest forbid locked keys forever lock
#classicism_types emptyTests newTests testStart testStep testSmall codeTest forbid locked keys forever lock
end Classicism.FinSettle
