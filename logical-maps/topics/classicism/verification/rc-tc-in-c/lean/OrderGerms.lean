import EmptyPairs
import ReadRank
namespace Classicism.OrderGerms
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open PersistentChain OrderedCovers Reaching OpenCone Heights Forest Bisim
set_option linter.unusedSectionVars false
variable {σ ι : Type} [Ty σ] [Ty ι]
variable (A : D ι) (r : ι → D ι) (g p : Prop)
theorem hold (w : boundedWO) (o : ordered A) (U : ι → D Prop) (a : ∀ i x, A i → U i x → x)
    (b : ∀ i x y, A i → U i x → U i y → x = y) (u : g) :
    ∃ p : Prop, p ∧ later p g ∧ ∀ i x, A i → U i x → later p x := by
  obtain ⟨q,t,h⟩ := boundGraph A w o U b a
  have l : later (g ∧ q) q := nec% (show g ∧ q → q from And.right)
  exact ⟨_,And.intro u t,nec% (show g ∧ q → g from And.left),
    fun i x d k => GateWords.link _ _ _ l (h i x d k)⟩
def graphTruth (F : ι → D σ) (i : ι) (x : Prop) := ∃ y, F i y ∧ x = F i y
def keeps (F : ι → D σ) := ∀ i y, F i y → later g (F i y)
theorem holdGraph (F : ι → D σ) (w : boundedWO) (o : ordered A) (u : g)
    (m : ∀ i y, F i y → A i) (k : ∀ i y z, F i y → F i z → y = z) :
    ∃ p : Prop, p ∧ later p g ∧ keeps p F := by
  have v : ∀ i x, A i → graphTruth F i x → x := by
    rintro i x _ ⟨y,t,b⟩
    exact (Iff.of_eq b).mpr t
  have f : ∀ i x y, A i → graphTruth F i x → graphTruth F i y → x = y := by
    rintro i x y _ ⟨j,h,l⟩ ⟨a,t,d⟩
    exact l.trans ((congrArg (F i) (k i j a h t)).trans d.symm)
  obtain ⟨q,t,l,h⟩ := hold A g w o _ v f u
  exact ⟨q,t,l,fun i y z => h i _ (m i y z) ⟨y,z,rfl⟩⟩
def aligns (F : ι → D ι) :=
   ∀ x y, F x y → (∀ a, r a x → ∃ b, r b y ∧ F a b) ∧ (∀ b, r b y → ∃ a, r a x ∧ F a b)
def shield (F : ι → D ι) := g ∧ aligns r F ∧ keeps g F
def masked (F : ι → D ι) (x y : ι) := p → F x y
theorem matched (F : ι → D ι) (x y : ι) (a : F x y) (t : keeps g F) :
    □ (masked (shield r g F) F x y) :=
  GateWords.link _ _ _ (nec% (show shield r g F → g from And.left)) (t x y a)
theorem testShield (F : ι → D ι) :
    test (ExtendGuard.dep r (shield r g F)) (masked (shield r g F) F) := by
  intro x y t
  constructor
  · rintro a ⟨u,k⟩
    obtain ⟨b,h,f⟩ := (u.2.1 x y (box_elim t u)).1 a k
    exact ⟨b,⟨u,h⟩,matched r g F a b f u.2.2⟩
  · rintro b ⟨u,k⟩
    obtain ⟨a,h,f⟩ := (u.2.1 x y (box_elim t u)).2 b k
    exact ⟨a,⟨u,h⟩,matched r g F a b f u.2.2⟩
theorem recognize (F : ι → D ι) (x y : ι) (w : boundedWO) (o : ordered A) (u : g)
    (m : ∀ i y, F i y → A i) (k : ∀ i y z, F i y → F i z → y = z)
    (h : aligns r F) (f : F x y) :
    ∃ p : Prop, p ∧ later p g ∧ node (ExtendGuard.dep r p) x = node (ExtendGuard.dep r p) y := by
  obtain ⟨q,t,l,b⟩ := holdGraph A g F w o u m k
  have v : later (shield r q F) q := nec% (show shield r q F → q from And.left)
  exact ⟨_,And.intro t ⟨h,b⟩,GateWords.link _ _ _ v l,
    (rowEq _ x y).mpr ⟨_,nec% (testShield r q F),matched r q F x y f b⟩⟩

def closedCut (x a : ι) := a = x ∨ r a x
variable (x y : ι)
theorem downCut (t : transitive r) (a b : ι)
    (m : closedCut r x a) (k : r b a) : closedCut r x b :=
  Or.inr (m.elim (fun v => v ▸ k) (fun v => t b a x k v))
theorem comparable (c : linearCuts r) : Chain r (closedCut r x) := by
  rintro a b (h|h) (k|k) n
  · exact False.elim (n (h.trans k.symm))
  · exact Or.inr (h.symm ▸ k)
  · exact Or.inl (k.symm ▸ h)
  · exact (c a b x h k).elim (fun t => False.elim (n t)) id
theorem wellOrdered (t : transitive r) (c : linearCuts r) (k : ∀ a, accessible r a) :
    ordered (closedCut r x) :=
  ⟨r,⟨fun a _ => irreflexive r a (k a),fun a b d _ _ _ => t a b d⟩,comparable r x c,
    BranchCore.wf r _ (downCut r x t) (fun a _ => k a)⟩
def paired (a b : ι) :=
  closedCut r x a ∧ closedCut r y b ∧ equal (ExtendGuard.dep r p) a b
theorem linked (u : p) (t : transitive r) : aligns r (paired r p x y) := by
  rintro a b ⟨v,w,f⟩
  constructor
  · intro z s
    obtain ⟨i,k,l⟩ := (matchNow _ _ _ f).1 z ⟨u,s⟩
    exact ⟨i,k.2,downCut r x t a z v s,downCut r y t b i w k.2,box_elim l⟩
  · intro i s
    obtain ⟨z,k,l⟩ := (matchNow _ _ _ f).2 i ⟨u,s⟩
    exact ⟨z,k.2,downCut r x t a z v k.2,downCut r y t b i w s,box_elim l⟩
theorem conflict (u : p) (k : ∀ a, accessible r a) (i z : ι)
    (v : node (ExtendGuard.dep r p) i = node (ExtendGuard.dep r p) z) : ¬r i z := by
  intro d
  have h := forward (ExtendGuard.dep r p) i z ⟨u,d⟩
  rw [v] at h
  exact noCycle _ _ (fun a _ _ => ExtendGuard.mono r _ a
    (nec% (show ExtendGuard.inc r (ExtendGuard.dep r p) from fun _ _ b => b.2)) (k a)) h
theorem single (u : p) (c : linearCuts r) (h : ∀ a, accessible r a)
    (i z a : ι) (v : paired r p x y i z) (l : paired r p x y i a) : z = a := by
  have j := ((rowEq _ i z).mpr v.2.2).symm.trans ((rowEq _ i a).mpr l.2.2)
  em_cases k : z = a
  · exact k
  · exact False.elim ((comparable r y c z a v.2.1 l.2.1 k).elim
      (conflict r p u h z a j) (conflict r p u h a z j.symm))
def alike := ∃ F, aligns r F ∧ F x y ∧
    (∀ a b, F a b → closedCut r x a) ∧ (∀ a b b', F a b → F a b' → b = b')
theorem exact (w : boundedWO) (u : g) (t : transitive r) (c : linearCuts r)
    (k : ∀ a, accessible r a) : alike r x y ↔
    ∃ p : Prop, p ∧ later p g ∧ node (ExtendGuard.dep r p) x = node (ExtendGuard.dep r p) y := by
  constructor
  · rintro ⟨F,d,f,m,b⟩
    exact recognize _ r g F x y w (wellOrdered r x t c k) u m b d f
  · rintro ⟨q,a,_,h⟩
    exact ⟨_,linked r q x y a t,⟨Or.inl rfl,Or.inl rfl,(rowEq _ _ _).mp h⟩,
      fun _ _ j => j.1,single r q x y a c k⟩

#classicism_check hold holdGraph matched testShield recognize downCut comparable wellOrdered linked conflict single exact
#classicism_types hold holdGraph matched testShield recognize downCut comparable wellOrdered linked conflict single exact
end Classicism.OrderGerms
