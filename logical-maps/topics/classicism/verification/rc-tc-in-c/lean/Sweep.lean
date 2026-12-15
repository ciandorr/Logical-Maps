import RowImages
import EmptyPairs
namespace Classicism.Sweep
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks CurrentRec
open PersistentChain OrderedCovers CoverLift SliceLift Unavoidable EmptyFailure
open QuotientBlocks Latent OpenCone
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (E : σ → D σ) (T : D σ) (g : Prop) (K : D σ → D σ)
variable (A : D ι) (q : ι → D ι) (P : D σ → D σ)
abbrev key (σ : Type) (g : Prop) := missed (allAt σ) g
abbrev pairKey (σ : Type) (g : Prop) := key (EmptyPairs.Label σ) g
def filterAt (U M : D σ) (x : σ) := U x ∧ P M x
def selected (U M : D σ) (x : σ) :=
  filterAt P U M x ∧ K (filterAt P U M) x
def stepAt (i : ι) (H : History ι σ) (x : σ) :=
  remains E T g A q i H x ∧ ∃ U M, small (allAt σ) g U ∧ key σ g M ∧
      coex U (remains E T g A q i H) ∧ selected K P U M x
abbrev levels := series q A (stepAt E T g K A q P)
abbrev valid := ∀ i, A i → good (stepAt E T g K A q P) (levels E T g K A q P) i
abbrev leftAt (i : ι) := remains E T g A q i (levels E T g K A q P)
variable (i j : ι)
theorem change (H J : History ι σ) (v : equalPos A q i j)
    (d : ∀ k, A k → q k i → ∀ z, H k z ↔ J k z)
    (x : σ) (b : stepAt E T g K A q P i H x) : stepAt E T g K A q P j J x := by
  obtain ⟨u,Y,M,l,p,m,s⟩ := b
  have a := sameRequest E T g A q i j H J v d
  exact ⟨(a x).mp u,Y,M,l,p,fun z => (m z).trans (a z),s⟩
theorem works (o : OrderLaws q A) (w : internalWF q A) : valid E T g K A q P :=
  solve q A _ o w (fun k _ L N t => change E T g K A q P k k L N (fun _ _ => Iff.rfl) t)
theorem transport (h : valid E T g K A q P) (a : A i) (b : A j) (v : equalPos A q i j)
    (x : σ) (d : levels E T g K A q P i x) : levels E T g K A q P j x :=
  (h j b x).mpr (change E T g K A q P i j _ _ v (fun _ _ _ _ => Iff.rfl) x ((h i a x).mp d))
theorem support : small (allAt σ) g (leftAt E T g K A q P i) :=
  nec% (show ∀ x, leftAt E T g K A q P i x → allAt σ x ∧ g from fun _ d => ⟨trivial,d.2.1⟩)
theorem enter (s : Selector K) (h : valid E T g K A q P) (a : A i) (M : D σ) (m : key σ g M)
    (x : σ) (v : leftAt E T g K A q P i x) (r : P M x) :
    ∃ y, levels E T g K A q P i y ∧ P M y := by
  let X := leftAt E T g K A q P i
  obtain ⟨y,t,k,_⟩ := s (filterAt P X M) ⟨x,v,r⟩
  exact ⟨y,(h i a y).mpr ⟨t.1,X,M,support E T g K A q P i,m,fun _ => Iff.rfl,t,k⟩,t.2⟩
theorem fresh (h : valid E T g K A q P) (a : A j) (x : σ) (d : levels E T g K A q P j x) :
    leftAt E T g K A q P j x := ((h j a x).mp d).1
theorem different (h : valid E T g K A q P) (a : A i) (b : A j) (r : q i j)
    (x y : σ) (d : levels E T g K A q P i x) (v : levels E T g K A q P j y) : ¬ E x y :=
  fun t => (fresh E T g K A q P j h b y v).2.2 ⟨i,x,a,r,d,t⟩
def read (W : D (EmptyPairs.Label σ)) (x : σ) :=
  pairKey σ g W ∧ selected K P (subtr (leftAt E T g K A q P i) (EmptyPairs.slot W True))
      (EmptyPairs.slot W False) x
theorem coded (s : Selector K) (h : valid E T g K A q P) (a : A i)
    (x : σ) (d : levels E T g K A q P i x) : see (read E T g K A q P i) x := by
  obtain ⟨_,U,M,l,m,t,v⟩ := (h i a x).mp d
  let X := leftAt E T g K A q P i
  let Z := subtr X U
  have z : key σ g Z := sameLayer _ _ X U (support E T g K A q P i) l t
  have k := EmptyPairs.emptyCode _ _ Z M z m
  let W := EmptyPairs.join Z M
  have eq : subtr X (EmptyPairs.slot W True) = U := by
    unfold W
    rw [EmptyPairs.leftSlot]
    exact invol X U
  have right : EmptyPairs.slot W False = M := EmptyPairs.rightSlot Z M
  obtain ⟨_,_,_,b⟩ := s (filterAt P U M) ⟨x,v.1⟩
  refine ⟨W,⟨k,?_⟩,?_⟩
  · change selected K P (subtr X (EmptyPairs.slot W True)) (EmptyPairs.slot W False) x
    rw [eq,right]
    exact v
  · intro y f
    have c : selected K P (subtr X (EmptyPairs.slot W True)) (EmptyPairs.slot W False) y := f.2
    rw [eq,right] at c
    exact (b x v.2).trans (b y c.2).symm

theorem usable (s : Selector K) (h : valid E T g K A q P) (a : A i)
    (e : equivR E) (b : restricted (pairKey σ g)) : doable E (levels E T g K A q P i) := by
  em_cases k : doable E (levels E T g K A q P i)
  · exact k
  · obtain ⟨d,w,n⟩ := hardField E _ e k _ (read E T g K A q P i)
      (fun _ _ t => t.1) (coded E T g K A q P i s h a)
    exact False.elim (n (b _ d w))
def past (x : σ) := earlierHit E A q (levels E T g K A q P) i x
theorem pastSafe (s : Selector K) (h : valid E T g K A q P) (a : A i)
    (e : equivR E) (b : restricted (pairKey σ g)) (d : initial A q) (z : RC (D σ)) :
    doable E (past E T g K A q P i) := by
  obtain ⟨B,o,l,t⟩ := d i a
  let V := fun j x => ∃ y, levels E T g K A q P j y ∧ E y x
  apply CoverLift.combine E B _ V e z o
  · rintro x ⟨j,y,v,p,m,r⟩
    obtain ⟨k,c,f⟩ := t j v p
    exact ⟨k,c,y,transport E T g K A q P j k h v (l k c) f y m,r⟩
  · intro j v
    obtain ⟨Y,k,u⟩ := usable E T g K A q P j s h (l j v) e b
    refine ⟨Y,k,?_⟩
    rintro x ⟨y,m,r⟩
    obtain ⟨w,f,p⟩ := u y m
    exact ⟨w,f,e.2.2 w y x p r⟩
theorem stillHard (s : Selector K) (h : valid E T g K A q P) (a : A i)
    (e : equivR E) (b : restricted (pairKey σ g)) (d : initial A q) (z : RC (D σ))
    (n : ¬doable E T) (t : g) : ¬doable E (leftAt E T g K A q P i) := by
  have r := pastSafe E T g K A q P i s h a e b d z
  exact fun v => PositiveType.avoid E T e n _ r
    (smaller E _ _ v (fun _ l => ⟨l.1,t,l.2⟩))
theorem shrinks (k : OrderLaws q A) (a : A i) (b : A j) (r : q i j)
    (x : σ) (t : leftAt E T g K A q P j x) : leftAt E T g K A q P i x := by
  refine ⟨t.1,t.2.1,?_⟩
  rintro ⟨m,y,w,l,v,p⟩
  exact t.2.2 ⟨m,y,w,k.2 m i j w a b l r,v,p⟩

#classicism_check change works transport support enter fresh different coded usable pastSafe stillHard shrinks
#classicism_types change works transport support enter fresh different coded usable pastSafe stillHard shrinks
end Classicism.Sweep
