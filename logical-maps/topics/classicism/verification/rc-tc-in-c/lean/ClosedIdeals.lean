import ClassProfiles
namespace Classicism.ClosedIdeals
open CurrentLevels ProductLevels LevelTests ClassProfiles ManyLevels
open MaskTest GateWords Heights GuardSize
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (B : D Prop) (W : Prop → σ → D σ) (x : σ)
theorem whole (b : enough B) : ¬negligible B W x (fun _ => True) := by
  intro k
  apply k
  constructor
  · intro u t
    obtain ⟨p,m,n,g⟩ := b u t
    exact ⟨p,⟨m,trivial⟩,n,g⟩
  · exact ProductLevels.lower _ _ _ ⟨pos _ _ b,
      fun _ _ _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,trivial⟩,h.2⟩⟩⟩
theorem off (A : D Prop) (b : ¬enough (sect B A)) : negligible B W x A := fun k => b k.1
theorem restrictIdeal (A C : D Prop) (m : ∀ p, B p → A p → C p)
    (b : negligible B W x C) : negligible B W x A := by
  rintro ⟨a,h⟩
  have c : enough (sect B C) := by
    intro u t
    obtain ⟨p,⟨i,j⟩,l,d⟩ := a u t
    exact ⟨p,⟨i,m p i j⟩,l,d⟩
  apply b
  refine ⟨c,CurrentLevels.trans _ _ _ _ (ProductLevels.lower _ _ _ ?_) h⟩
  refine ⟨pos _ _ a,?_⟩
  intro p q z
  have r := (dom _ _ _).mp q
  exact ⟨fun t => ⟨r,t.2⟩,fun t => ⟨⟨r.1,m p r.1 r.2⟩,t.2⟩⟩
variable (A : D Prop) (J : D ι) (U : ι → D Prop)
def cv := ∀ p, B p → A p → ∃ i, J i ∧ U i p
theorem disjointify (r : FutureRec.RC ι) (c : cv B A J U) :
    ∃ V, divides J V (base (sect B A) x) ∧ ∀ i p, V i p → U i p := by
  obtain ⟨K,k⟩ := FutureRec.hasSelector r
  let R := fun p i => J i ∧ U i p
  let V := fun i p => R p i ∧ K (R p) i
  refine ⟨V,⟨?_,?_⟩,fun _ _ h => h.1.2⟩
  · intro p q
    have e := (dom _ _ _).mp q
    obtain ⟨i,m,t,_⟩ := k (R p) (c p e.1 e.2)
    exact ⟨i,m.1,m,t⟩
  · intro p q i j _ _ d f
    obtain ⟨_,_,_,l⟩ := k (R p) ⟨i,d.1⟩
    exact (l i d.2).trans (l j f.2).symm
theorem union (d : inductionR (below W)) (n : narrow J)
    (rc : FutureRec.RC Prop) (rr : FutureRec.RC (Row σ)) (r : FutureRec.RC ι)
    (c : cv B A J U) (h : ∀ i, J i → negligible B W x (U i)) : negligible B W x A := by
  rintro ⟨a,t⟩
  let X := base (sect B A) x
  obtain ⟨V,q,l⟩ := disjointify B x A J U r c
  obtain ⟨i,j,k,m⟩ := win W J V d n rc rr X (pos _ _ a) q
  have g := h i j
  have e : ∀ p, domR (cut X (V i)) p → sect B (U i) p := by
    intro p y
    obtain ⟨b,f⟩ := (domCut _ _ _).mp y
    exact ⟨((dom _ _ _).mp f).1,l i p b⟩
  apply g
  constructor
  · intro u w
    obtain ⟨p,b,f,z⟩ := k.1 u w
    exact ⟨p,e p b,f,z⟩
  · apply CurrentLevels.trans _ _ _ _ _ t
    apply CurrentLevels.trans _ _ _ _ _ m
    apply ProductLevels.lower
    refine ⟨k.1,?_⟩
    intro p y z
    exact ⟨fun t' => ⟨((domCut _ _ _).mp y).1,
        (dom _ _ _).mp ((domCut _ _ _).mp y).2,t'.2⟩,
      fun t' => ⟨e p y,t'.2.2⟩⟩

#classicism_check whole off restrictIdeal disjointify union
#classicism_types whole off restrictIdeal disjointify union
end Classicism.ClosedIdeals
