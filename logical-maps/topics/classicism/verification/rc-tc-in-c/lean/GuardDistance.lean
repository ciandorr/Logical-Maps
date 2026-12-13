import TwinFields
namespace Classicism.GuardDistance
open FutureRec MaskTest Protected PersistentChain Blocks FailedCell
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (E : σ → D σ) (B : D Prop) (r : Prop → D Prop)
def upto (i j : Prop) := i = j ∨ r i j
def step (i : Prop) (x y : σ) :=
  ∃ b, B b ∧ upto r b i ∧ fragment E b x y
def joined (i : Prop) (x y : σ) :=
  ∀ P : D σ, (∀ a b, step E B r i a b → P a → P b) → P x → P y
def bounds (i q : Prop) := q ∧ ∀ b, B b → upto r b i → □ (q → b)
def small := ∀ i, B i → ∃ q, bounds B r i q
def base := (∀ b, B b → b) ∧ ∀ p : Prop, p → ∃ b, B b ∧ □ (b → p)
theorem one (i : Prop) (x y : σ) (h : step E B r i x y) : joined E B r i x y :=
  fun _ k => k x y h
theorem refl (i : Prop) (x : σ) : joined E B r i x x :=
  fun _ _ k => k
theorem flip (i : Prop) (x y : σ) (h : step E B r i x y) : step E B r i y x := by
  obtain ⟨b,j,c,f⟩ := h
  exact ⟨b,j,c,TwinFields.symmetric _ _ _ _ f⟩
theorem rev (i : Prop) (x y : σ) (h : joined E B r i x y) :
    joined E B r i y x := by
  intro P k t
  exact h (fun a => P a → P x) (fun a b l g u => g (k b a (flip _ _ _ i a b l) u))
    (fun a => a) t
theorem add (i : Prop) (x y z : σ) (g : joined E B r i x y)
    (h : joined E B r i y z) : joined E B r i x z :=
  fun P k t => h P k (g P k t)
theorem upTrans (o : OrderLaws r B) (i j k : Prop) (a : B i) (b : B j) (c : B k)
    (g : upto r i j) (h : upto r j k) : upto r i k := by
  rcases g with g|g
  · subst j
    exact h
  rcases h with h|h
  · subst k
    exact Or.inr g
  exact Or.inr (o.2 i j k a b c g h)
theorem lift (o : OrderLaws r B) (i j : Prop) (b : B i) (c : B j) (l : upto r i j)
    (x y : σ) (g : joined E B r i x y) : joined E B r j x y := by
  intro P k
  apply g P
  rintro u v ⟨a,t,m,f⟩
  exact k u v ⟨a,t,upTrans _ _ o a i j t b c m l,f⟩
theorem bound (i q : Prop) (k : bounds B r i q)
    (x y : σ) (g : joined E B r i x y) : fragment E q x y := by
  apply g (fragment E q x) _ (Protected.self E q x)
  rintro u v ⟨b,h,l,t⟩ w
  exact TwinFields.trans E q x u v w (GateWords.link _ _ _ (k.2 b h l) t)
theorem sub (e : equivR E) (a : base B) (i : Prop) (x y : σ)
    (g : joined E B r i x y) : E x y := by
  apply g (E x) _ (e.1 x)
  rintro u v ⟨b,h,_,t⟩ w
  exact e.2.2 x u v w (implies E e b (a.1 b h) _ _ t)
def rank (x y : σ) (i : Prop) :=
  B i ∧ joined E B r i x y ∧ ∀ j, B j → joined E B r j x y → upto r i j
theorem existsRank (e : equivR E) (a : base B) (m : Minima r B)
    (x y : σ) (h : E x y) : ∃ i, rank E B r x y i := by
  have t : Q E x y := fun z => ⟨e.2.2 y x z (e.2.1 x y h),e.2.2 x y z h⟩
  obtain ⟨b,k,f⟩ := a.2 _ t
  exact m (fun i => joined E B r i x y) ⟨b,k,one _ _ _ b x y ⟨b,k,Or.inl rfl,f⟩⟩

theorem leAnti (o : OrderLaws r B) (i j : Prop) (b : B i) (c : B j)
    (g : upto r i j) (h : upto r j i) : i = j := by
  rcases g with t|t
  · exact t
  rcases h with s|s
  · exact s.symm
  exact False.elim (o.1 i b (o.2 i j i b c b t s))
theorem unique (o : OrderLaws r B) (x y : σ) (i j : Prop)
    (g : rank E B r x y i) (h : rank E B r x y j) : i = j :=
  leAnti _ _ o i j g.1 h.1 (g.2.2 j h.1 h.2.1) (h.2.2 i g.1 g.2.1)
theorem upper (o : OrderLaws r B) (x y z : σ) (i j k : Prop)
    (g : rank E B r x y i) (h : rank E B r y z j) (t : rank E B r x z k)
    (l : upto r i j) : upto r k j :=
  t.2.2 j h.1 (add E B r j x y z (lift E B r o i j g.1 h.1 l x y g.2.1) h.2.1)
theorem lower (o : OrderLaws r B) (m : Minima r B) (x y : σ) (i j : Prop)
    (g : rank E B r x y i) (b : B j) (f : ¬joined E B r j x y) : r j i := by
  have t : j ≠ i := by
    intro l
    subst j
    exact f g.2.1
  rcases LexOrder.chain _ _ m j i b g.1 t with l|l
  · exact l
  exact False.elim (f (lift E B r o i j g.1 b (Or.inr l) x y g.2.1))
theorem split (o : OrderLaws r B) (m : Minima r B) (x y : σ) (i j q : Prop)
    (g : rank E B r x y i) (b : B j) (k : bounds B r j q)
    (s : ◇ (q ∧ ¬Q E x y)) : r j i := by
  apply lower E B r o m x y i j g b
  intro a
  exact not_dia_of_box_not _ (modal_K _ _ (nec% (show
    (q → Q E x y) → ¬(q ∧ ¬Q E x y) from fun u v => v.2 (u v.1)))
    (bound E B r j q k x y a)) s
theorem change (x y u v : σ) (i : Prop)
    (a : joined E B r i x u) (b : joined E B r i y v)
    (c : joined E B r i x y) : joined E B r i u v :=
  add _ _ _ i u x v (rev _ _ _ i x u a) (add _ _ _ i x y v c b)
theorem same (o : OrderLaws r B) (x y u v : σ) (i j : Prop)
    (g : rank E B r x y i) (h : rank E B r u v j)
    (a : joined E B r i x u) (b : joined E B r i y v)
    (c : joined E B r j x u) (d : joined E B r j y v) : i = j :=
  leAnti _ _ o i j g.1 h.1
    (g.2.2 j h.1 (change _ _ _ u v x y j (rev _ _ _ j x u c) (rev _ _ _ j y v d) h.2.1))
    (h.2.2 i g.1 (change _ _ _ x y u v i a b g.2.1))

#classicism_check one refl flip rev add upTrans lift bound sub existsRank leAnti unique upper lower split change same
#classicism_types one refl flip rev add upTrans lift bound sub existsRank leAnti unique upper lower split change same
end Classicism.GuardDistance
