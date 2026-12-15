import Catalogue
namespace Classicism.RemoteMap
open FutureRec Heights Forest CurrentHeight MaskTest CutSwitch PersistentChain BranchTower AtomicJoin
open Catalogue BranchEnd
set_option linter.unusedSectionVars false
variable {ι α σ : Type} [Ty ι] [Ty α] [Ty σ]
variable (g c : Prop) (K : D σ → D σ) (E : σ → D σ)
variable (F : ι → Tree α) (A : D ι) (x : Tree α)
def reduce := SmallRank.root c (Contract.cut g c) K E x
def projected (i : ι) := reduce g c K E (F i)
theorem law (s : later c g) : legal c (Contract.cut (α := α) g c) :=
  modal_K _ _ (nec% (Contract.cutLaws g c)) (bare s)
theorem carryHull (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (w : hull g (fun z => ∃ i, A i ∧ F i = z) (segment g x)) :
    hull c (terms A (projected g c K E F)) (segment c (reduce g c K E x)) := by
  let H := reduce (α := α) g c K E
  have d : □ (∀ i, prior c i (H x) ↔ ∃ z, Contract.cut g c z x ∧ H z = i) :=
    SmallRank.everywhere c _ K E x a0 v (law g c s)
  have h := JoinDomain.trim _ _ _ s _ w
  constructor
  · rintro _ ⟨i,t,rfl⟩
    exact mpG (mpG (carry (nec% (show (∀ y, prior c y (H x) ↔
        ∃ z, Contract.cut g c z x ∧ H z = y) → Contract.cut g c (F i) x →
        prior c (H (F i)) (H x) from fun m u => (m _).mpr ⟨_,u,rfl⟩))) (carry d))
      (h.1 _ ⟨i,t,rfl⟩)
  · intro P u
    have m := h.2 (fun i => P (H i)) (by
      rintro _ ⟨i,t,rfl⟩
      exact u _ ⟨i,t,rfl⟩)
    have b : (∀ y, prior c y (H x) ↔ ∃ z, Contract.cut g c z x ∧ H z = y) →
        (∀ z, Contract.cut g c z x → P (H z)) → sub (segment c (H x)) P := by
      intro j t y e
      obtain ⟨z,h',rfl⟩ := (j _).mp e
      exact t _ h'
    exact modal_K _ _ (modal_K _ _ (nec% b) d) m
variable (L : D ι) (r : ι → D ι)
theorem moveList (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (w : ∀ i, L i → hull g (fun z => ∃ j, part L r i j ∧ F j = z) (segment g (F i))) :
    list c L r (projected g c K E F) :=
  fun i h => ⟨isRank c _ _,carryHull g c K E F _ _ s a0 v (w i h)⟩
variable (J : D α → D α) (R : α → D α)
abbrev source := stages g J R
abbrev send := projected g c K E (endOf g J R)
theorem old (b0 : ∃ a : α, a = a) (t : active g J R) (q : ◇ g) :
    list g (source g J R) lt (endOf g J R) := by
  intro B h
  refine ⟨isRank g _ _,?_⟩
  have z : segment g (endOf g J R B) = B :=
    cutId g J R B b0 (RemoteTower.branchAt g J R B b0 t h) t
  rw [z]
  have w := RemoteTower.wholeCut g J R B b0 t q h
  constructor
  · rintro _ ⟨V,⟨k,l⟩,rfl⟩
    exact w.1 _ ⟨V,k,l,rfl⟩
  · intro P u
    apply w.2
    rintro _ ⟨V,k,l,rfl⟩
    exact u _ ⟨V,⟨k,l⟩,rfl⟩
theorem moved (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c) :
    list c (source g J R) lt (send g c K E J R) :=
  moveList g c K E _ _ _ s a0 v (fun _ h =>
    (old g J R b0 t (dia_mono _ _ s p) _ h).2)

def transfer (B : D (N α)) := segment c (send g c K E J R B)
def entire := Catalogue.covers c K E (source g J R) (send g c K E J R)
theorem lands (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c) :
    ∀ B, source g J R B → stages c K E (transfer g c K E J R B) :=
  recognize _ K E _ _ _ a0 v (moved g c K E J R s a0 v b0 t p)
    (RemoteTower.law g J R) (RemoteTower.order g J R b0 t)
theorem preserves (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c) (B Q : D (N α))
    (k : source g J R B) (h : source g J R Q) (l : lt B Q) :
    lt (transfer g c K E J R B) (transfer g c K E J R Q) :=
  Catalogue.strict _ K E _ _ _ _ _ a0 v p (moved g c K E J R s a0 v b0 t p) k h l
theorem initial (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c) (B : D (N α)) (Q : D (N σ))
    (k : source g J R B) (h : stages c K E Q) (l : lt Q (transfer g c K E J R B)) :
    ∃ C, source g J R C ∧ lt C B ∧ Q = transfer g c K E J R C :=
  Catalogue.initial _ K E _ _ _ _ _ a0 v (moved g c K E J R s a0 v b0 t p)
    (RemoteTower.law g J R) (RemoteTower.order g J R b0 t) h k l
theorem growth (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c) :
    entire g c K E J R ↔ ¬JoinDomain.existsAt (terms (source g J R) (send g c K E J R)) c :=
  Catalogue.noJoin _ K E _ _ _ a0 v p (moved g c K E J R s a0 v b0 t p)
    (RemoteTower.law g J R) (RemoteTower.order g J R b0 t)
theorem growthOfJoin (s : later c g) (a0 : ∃ a : σ, a = a) (v : active c K E)
    (b0 : ∃ a : α, a = a) (t : active g J R) (p : ◇ c)
    (u : JoinDomain.existsAt (RemoteTower.labels g J R) c) : ¬entire g c K E J R := by
  intro h
  apply (growth g c K E J R s a0 v b0 t p).mp h
  obtain ⟨S,k⟩ := u
  let f := reduce (α := D α) g c K E
  let T := fun j => ∃ z, S z ∧ f z = j
  refine ⟨T,?_,?_⟩
  · rintro _ ⟨Q,d,rfl⟩
    let z := endOf g J R Q
    exact mpG (carry (nec% (show S z → T (f z) from fun e => ⟨z,e,rfl⟩)))
      (k.1 _ ⟨Q,d,rfl⟩)
  · intro P j
    have y := k.2 (fun z => P (f z)) (by
      rintro _ ⟨Q,d,rfl⟩
      exact j _ ⟨Q,d,rfl⟩)
    exact modal_K _ _ (nec% (show sub S (fun z => P (f z)) → sub T P from
      fun w i m => m.elim fun z n => n.2 ▸ w z n.1)) y

#classicism_check law carryHull moveList old moved lands preserves initial growth growthOfJoin
#classicism_types law carryHull moveList old moved lands preserves initial growth growthOfJoin
end Classicism.RemoteMap
