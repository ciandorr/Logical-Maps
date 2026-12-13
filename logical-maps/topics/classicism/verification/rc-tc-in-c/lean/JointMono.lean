import ReadRank
namespace Classicism.JointMono
open Forest Heights FutureRec CurrentHeight ReadRank
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g p q : Prop)
def locked := later g (¬p → later g (¬p))
def split := later p g ∧ later q g ∧ later g (p ∨ q) ∧ locked g p ∧ locked g q
def pair (x y : Tree α) := (p → agree g p x y) ∧ (q → agree g q x y)
def recovers (x : Tree α) := ∀ y, g → member g x → member g y → pair g p q x y → x = y
variable (x y a : Tree α)
theorem againLocked (s : locked g p) : □ (locked g p) := bare s
theorem againSplit (s : split g p q) : □ (split g p q) :=
  modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _ (modal_K _ _
   (nec% (show later p g → later q g → later g (p ∨ q) → locked g p → locked g q →
    split g p q from fun b c d e f => ⟨b,c,d,e,f⟩)) (bare s.1)) (bare s.2.1))
    (bare s.2.2.1)) (againLocked _ _ s.2.2.2.1)) (againLocked _ _ s.2.2.2.2)
theorem laterAgree (s : locked g p) (u : g) (d : p → agree g p x y) :
    later g (p → agree g p x y) := by
  em_cases h : p
  · exact mpG (carry (nec% (show agree g p x y → p → agree g p x y from
      fun l _ => l))) (carry (necessity_of_identity _ _ (d h)))
  · exact mpG (carry (nec% (show ¬p → p → agree g p x y from
      fun k j => False.elim (k j)))) (now u s h)
theorem laterPair (s : split g p q) (u : g) (d : pair g p q x y) :
    later g (pair g p q x y) :=
  both (laterAgree g p x y s.2.2.2.1 u d.1) (laterAgree g q x y s.2.2.2.2 u d.2)
theorem flipPair (d : pair g p q x y) : pair g p q y x :=
  ⟨fun u => Eq.symm (d.1 u),fun v => Eq.symm (d.2 v)⟩
theorem matched (s : split g p q) (d : pair g p q x y) (l : prior g a x) :
    ∃ b, prior g b y ∧ pair g p q a b := by
  em_cases u : p
  · obtain ⟨b,k,j⟩ := ReadRank.back g p x y a s.1 u (d.1 u) l
    refine ⟨b,k,fun _ => j,?_⟩
    intro v
    obtain ⟨c,r,i⟩ := ReadRank.back g q x y a s.2.1 v (d.2 v) l
    have e := coincide g p q y a b c s.1 s.2.1 u v k r (Eq.symm j) (Eq.symm i)
    rw [e]
    exact i
  · have v := (now (priorPersistent g a x l).1 s.2.2.1).elim (fun k => False.elim (u k)) id
    obtain ⟨c,r,i⟩ := ReadRank.back g q x y a s.2.1 v (d.2 v) l
    exact ⟨c,r,fun w => False.elim (u w),fun _ => i⟩
theorem equalCuts (s : split g p q) (d : g → pair g p q x y)
    (w : ∀ b, prior g b x → recovers g p q b) :
    ∀ a, prior g a x ↔ prior g a y := by
  intro b
  constructor
  · intro h
    have u := (priorPersistent g b x h).1
    obtain ⟨c,k,j⟩ := matched g p q x y b s (d u) h
    have e := w b h c u (priorMember g _ _ h).1 (priorMember g _ _ k).1 j
    rw [e]
    exact k
  · intro h
    have u := (priorPersistent g b y h).1
    obtain ⟨c,k,j⟩ := matched g p q y x b s (flipPair g p q x y (d u)) h
    have e := w c k b u (priorMember g _ _ k).1 (priorMember g _ _ h).1
      (flipPair g p q b c j)
    rw [←e]
    exact k
theorem prog (s : split g p q) :
    ∀ x : Tree α, below (prior g) (recovers g p q) x → recovers g p q x := by
  intro b t c u i j e
  apply Forest.ext g _ _ i j
  exact modal_K _ _ (modal_K _ _ (modal_K _ _
    (nec% (equalCuts g p q b c)) (againSplit g p q s)) (laterPair g p q b c s u e)) t
theorem joint (s : split g p q) : recovers g p q x :=
  useInduction g (recovers g p q) (modal_K _ _ (nec% (prog (α := α) g p q))
    (againSplit g p q s)) x
#classicism_check againLocked againSplit laterAgree laterPair flipPair matched equalCuts prog joint
#classicism_types againLocked againSplit laterAgree laterPair flipPair matched equalCuts prog joint
end Classicism.JointMono
