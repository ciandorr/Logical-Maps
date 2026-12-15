import Compression
namespace Classicism.Bisim
open FutureRec
set_option linter.unusedSectionVars false
variable {ι : Type} [Ty ι] (r : ι → ι → Prop) (Z Y : ι → ι → Prop)

def matchPair (x y : ι) :=
  (∀ a, r a x → ∃ b, r b y ∧ □ (Z a b)) ∧
  (∀ b, r b y → ∃ a, r a x ∧ □ (Z a b))
def test := ∀ x y, □ (Z x y) → matchPair r Z x y
def equal (x y : ι) := ∃ R, □ (test r R) ∧ □ (R x y)
def rev (x y : ι) := Z y x
def comp (x z : ι) := ∃ y, □ (Z x y) ∧ □ (Y y z)

theorem sameTest : test r (fun x y => x = y) := by
  intro x y e
  have h := box_elim e
  subst y
  exact ⟨fun a k => ⟨a,k,nec% (Eq.refl a)⟩,fun b k => ⟨b,k,nec% (Eq.refl b)⟩⟩
theorem reverseTest (h : test r Z) : test r (rev Z) :=
  fun x y e => ⟨(h y x e).2,(h y x e).1⟩
theorem combine (x y z : ι) (p : □ (Z x y)) (q : □ (Y y z)) : □ (comp Z Y x z) :=
  modal_K _ _ (modal_K _ _ (nec% (show □ (Z x y) → □ (Y y z) → comp Z Y x z
    from fun a b => ⟨y,a,b⟩)) (modal_four _ p)) (modal_four _ q)
theorem compTest (h : test r Z) (j : test r Y) : test r (comp Z Y) := by
  intro x z w
  obtain ⟨y,p,q⟩ := box_elim w
  constructor
  · intro a k
    obtain ⟨b,t,l⟩ := (h _ _ p).1 a k
    obtain ⟨c,u,f⟩ := (j _ _ q).1 b t
    exact ⟨c,u,combine Z Y a b c l f⟩
  · intro c k
    obtain ⟨b,t,l⟩ := (j _ _ q).2 c k
    obtain ⟨a,u,f⟩ := (h _ _ p).2 b t
    exact ⟨a,u,combine Z Y a b c f l⟩

variable (x y z : ι)
theorem self : equal r x x :=
  ⟨fun a b => a = b,nec% (sameTest r),nec% (Eq.refl x)⟩
theorem swap (h : equal r x y) : equal r y x := by
  obtain ⟨S,t,k⟩ := h
  exact ⟨rev S,modal_K _ _ (nec% (reverseTest r S)) t,k⟩
theorem chain (h : equal r x y) (k : equal r y z) : equal r x z := by
  obtain ⟨S,t,p⟩ := h
  obtain ⟨T,u,q⟩ := k
  exact ⟨comp S T, modal_K _ _ (modal_K _ _ (nec% (compTest r S T)) t) u,combine S T x y z p q⟩
theorem persist (e : equal r x y) : □ (equal r x y) := by
  obtain ⟨S,t,p⟩ := e
  exact modal_K _ _ (modal_K _ _ (nec% (show □ (test r S) → □ (S x y) → equal r x y
    from fun u k => ⟨S,u,k⟩)) (modal_four _ t)) (modal_four _ p)
theorem matchNow (e : equal r x y) : matchPair r (equal r) x y := by
  obtain ⟨S,t,p⟩ := e
  constructor
  · intro a k
    obtain ⟨b,u,m⟩ := (box_elim t x y p).1 a k
    exact ⟨b,u,persist r a b ⟨S,t,m⟩⟩
  · intro b k
    obtain ⟨a,u,m⟩ := (box_elim t x y p).2 b k
    exact ⟨a,u,persist r a b ⟨S,t,m⟩⟩

def node := equal r x
theorem atRow (e : equal r x y) : ∀ t, equal r x t ↔ equal r y t :=
  fun t => ⟨chain r y x t (swap r x y e),chain r x y t e⟩
theorem rowEq : node r x = node r y ↔ equal r x y := by
  constructor
  · intro h
    have a : node r y y := self r y
    rw [← h] at a
    exact a
  · intro h
    exact intensionality _ _ (modal_K _ _ (nec% (atRow r x y)) (persist r x y h))


def edge (X Y : ι → Prop) := ∃ a b, r a b ∧ node r a = X ∧ node r b = Y
def cutOf (Y X : ι → Prop) := edge r X Y

theorem forward (h : r x y) : edge r (node r x) (node r y) := ⟨x,y,h,rfl,rfl⟩
theorem backward : Compression.back r (edge r) (node r) := by
  rintro a v ⟨c,b,k,t,u⟩
  have m := matchNow r b a ((rowEq r b a).mp u)
  obtain ⟨d,e,f⟩ := m.1 _ k
  exact ⟨d,e,((rowEq r c d).mpr (box_elim f)).symm.trans t⟩
theorem accessibleNode (k : accessible r x) : accessible (edge r) (node r x) :=
  Compression.transport r _ _ (nec% (backward r)) x k
theorem accessibleAll (h : ∀ a b, r a b → accessible r a) :
    ∀ A B, edge r A B → accessible (edge r) A := by
  rintro _ _ ⟨a,b,t,rfl,rfl⟩
  exact accessibleNode r a (h a b t)
theorem whole (h : □ (∀ a b, r a b → accessible r a)) :
    ∀ u, accessible (edge r) u := by
  intro u
  apply accProgress
  exact modal_K _ _ (nec% (show (∀ a b, r a b → accessible r a) →
    ∀ z, edge r z u → accessible (edge r) z from fun s z => accessibleAll r s z u)) h
theorem irreflexive (u : ι) (h : accessible r u) : ¬r u u := by
  let P := fun x => ¬r x x
  have q : progressive r P := by
    apply nec% (show ∀ a, below r P a → P a from
      fun a k l => box_elim k a l l)
  exact accAt r P q u h
theorem noCycle (u : ι → Prop) (k : ∀ a b, r a b → accessible r a) :
    ¬edge r u u := fun t => irreflexive (edge r) u (accessibleAll r k u u t) t
theorem quotientTrans (t : ∀ a b c, r a b → r b c → r a c) :
    ∀ A B C, edge r A B → edge r B C → edge r A C := by
  rintro A B C p ⟨b,c,k,rfl,rfl⟩
  obtain ⟨a,m,rfl⟩ := backward r b A p
  exact forward r a c (t a b c m k)

def linearCuts := ∀ a b c, r a c → r b c → a = b ∨ r a b ∨ r b a
theorem quotientLinear (l : linearCuts r) : linearCuts (edge r) := by
  rintro A B C p ⟨b,c,k,rfl,rfl⟩
  obtain ⟨a,m,rfl⟩ := backward r c A p
  rcases l a b c m k with e|f|g
  · exact Or.inl (congrArg (node r) e)
  · exact Or.inr (Or.inl (forward r a b f))
  · exact Or.inr (Or.inr (forward r b a g))
theorem localInj (k : ∀ a b, r a b → accessible r a)
    (l : linearCuts r) (s : r x z) (t : r y z) (h : node r x = node r y) :
    x = y := by
  rcases l x y z s t with e|f|u
  · exact e
  · have a := forward r x y f
    rw [h] at a
    exact False.elim (noCycle r _ k a)
  · have a := forward r y x u
    rw [h] at a
    exact False.elim (noCycle r _ k a)


def sameCut (a b : ι) := cutOf r (node r a) = cutOf r (node r b)
theorem underEqual (e : sameCut r x y) (t : r z x) :
    ∃ b, r b y ∧ □ (sameCut r z b) := by
  have k : cutOf r (node r x) (node r z) := forward r z x t
  unfold sameCut at e
  rw [e] at k
  obtain ⟨b,u,v⟩ := backward r y _ k
  exact ⟨b,u,necessity_of_identity _ _ (congrArg (cutOf r) v.symm)⟩
theorem cutTest : test r (sameCut r) := by
  intro a b k
  constructor
  · exact fun c => underEqual r a b c (box_elim k)
  · intro d h
    obtain ⟨c,t,u⟩ := underEqual r b a d (Eq.symm (box_elim k)) h
    exact ⟨c,t,necessity_of_identity _ _ (Eq.symm (box_elim u))⟩
theorem extensional (e : cutOf r (node r x) = cutOf r (node r y)) :
    node r x = node r y :=
  (rowEq r x y).mpr ⟨sameCut r,nec% (cutTest r),necessity_of_identity _ _ e⟩
theorem byComparison (e : □ (∀ w, edge r w (node r x) ↔ edge r w (node r y))) :
    node r x = node r y :=
  extensional r x y (intensionality _ _ e)

#classicism_check sameTest reverseTest combine compTest self swap chain persist matchNow atRow rowEq forward backward accessibleNode accessibleAll whole irreflexive noCycle quotientTrans quotientLinear localInj underEqual cutTest extensional byComparison
#classicism_types sameTest reverseTest combine compTest self swap chain persist matchNow atRow rowEq forward backward accessibleNode accessibleAll whole irreflexive noCycle quotientTrans quotientLinear localInj underEqual cutTest extensional byComparison
end Classicism.Bisim
