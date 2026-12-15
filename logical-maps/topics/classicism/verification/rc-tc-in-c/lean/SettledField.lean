import HeightBasis
namespace Classicism.SettledField
open FutureRec Blocks Switches LexOrder MaskTest Support OutputBlocks
open Reaching OpenCone Heights Forest Bisim Latent CofinalPart OrderGerms
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
variable (A : D σ) (q r : σ → D σ) (g : Prop) (G : σ → D Prop)
variable (p t : Prop) (x y : σ)
def inside (x : σ) := A x ∧ later p (part A r G p x)
theorem keepsPart (k : later t p) (h : part A r G p y) : part A r G t y := by
  refine ⟨h.1,?_⟩
  intro z l e
  obtain ⟨b,s,a,d⟩ := h.2 z l e
  exact ⟨b,s,a,GateWords.link _ _ _ k d⟩
theorem forward (k : later t p) (h : inside A r G p y) : inside A r G t y :=
  ⟨h.1,mpG (mpG (carry (nec% (keepsPart A r G p t y))) (carry (bare k)))
    (GateWords.link _ _ _ k h.2)⟩
def narrow (y : σ) := p ∧ part A r G p y
theorem activate (m : part A r G p y) : inside A r G (narrow A r G p y) y := by
  let v := narrow A r G p y
  have k : later v p := nec% (show v → p from And.left)
  have t : later v (part A r G p y) := nec% (show v → part A r G p y from And.right)
  exact ⟨m.1,mpG (mpG (carry (nec% (keepsPart A r G p v y))) (carry (bare k))) t⟩
theorem one (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (a : A y) (l : ordered (closedCut r y)) :
    ∃ t : Prop, guards g t ∧ inside A r G t y := by
  obtain ⟨p,v,k⟩ := readyAt A r g G w z h u y l
  have d : part A r G p y := ⟨a,k⟩
  exact ⟨_,⟨And.intro v.1 d, GateWords.link _ _ _
    (nec% (show narrow A r G p y → p from And.left)) v.2⟩,activate A r G p y d⟩
theorem persists (m : ∀ a, A a → □ (A a)) (h : inside A r G p y) :
    □ (inside A r G p y) := modal_K _ _ (modal_K _ _
      (nec% (show A y → later p (part A r G p y) → inside A r G p y from And.intro))
      (m y h.1)) (bare h.2)
theorem before (m : ∀ a, A a → □ (A a)) (s : □ (transitive r))
    (v : persistent g r) (j : later p g) : closed A r (inside A r G p) := by
  refine ⟨fun _ d => d.1,?_⟩
  intro a b t e k
  have l : transitive r → part A r G p b → A a → r a b → part A r G p a :=
    fun o => (CofinalPart.down A r G o p).2 a b
  exact ⟨e,mpG (mpG (mpG (carry (modal_K _ _ (nec% l) s)) t.2)
    (carry (m a e))) (GateWords.link _ _ _ j (v a b k).2)⟩
theorem fixed (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (l : ∀ x, A x → ordered (closedCut r x)) (t : transitive q)
    (s : positional A q r) (k : RC σ) (j : limits A q (guards g)) :
    ∃ p : Prop, guards g p ∧ cofinal A q (inside A r G p) := by
  obtain ⟨p,d,a⟩ := press A q t s.1 k (guards g) j (inside A r G)
    (fun y i => one A r g G y w z h u i (l y i))
  exact ⟨p,d,fun x h => (a x h).elim (fun y v => ⟨y,v.1.2,v.2⟩)⟩

def signed (P : D σ) (x : σ) (v : Prop) :=
  (P x ∧ v = P x) ∨ (¬ P x ∧ v = (¬ P x))
variable (P : D σ)
theorem request : asks A (signed P) := by
  intro a _
  em_cases h : P a
  · exact ⟨_,Or.inl ⟨h,rfl⟩,h⟩
  · exact ⟨_,Or.inr ⟨h,rfl⟩,h⟩
def pins (p : Prop) (P : D σ) (x : σ) :=
  (P x → later p (P x)) ∧ (¬P x → later p (¬P x))
theorem pinsAt (k : part A r (signed P) p x) : pins p P x := by
  obtain ⟨v,t,_,h⟩ := (refineField A r (signed P) p x k).2
  rcases t with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨fun _ => h,fun e => False.elim (e a)⟩
  · exact ⟨fun e => False.elim (a e),fun _ => h⟩
theorem pinsAll (k : inside A r (signed P) p x) : later p (pins p P x) :=
  mpG (carry (nec% (pinsAt A r p x P))) k.2
def large (B : D σ) :=
  cofinal A q B ∧ closed A r B ∧
  (∀ x, A x → ∃ y, B y ∧ ∀ z, q y z ↔ q x z) ∧
  ∃ b, B b ∧ falls B q r g b
theorem richField (w : boundedWO) (z : RC Prop) (h : asks A G) (u : g)
    (l : ∀ x, A x → ordered (closedCut r x)) (t : transitive q)
    (s : positional A q r) (k : RC σ) (j : limits A q (guards g))
    (e : limits A q (missed (allAt σ) g)) (v : □ (transitive r))
    (m : persistent g r) (a : ∀ x, A x → □ (A x)) :
    ∃ p, guards g p ∧ large A q r g (inside A r G p) := by
  obtain ⟨p,b,c⟩ := fixed A q r g G w z h u l t s k j
  have d := before A r g G p a v m b.2
  have h' := restrictPos A q r _ s c d
  have f := restrictLimit A q r _ t s c d _ e
  obtain ⟨i,n,u'⟩ := fromLimits _ q g t k f
  exact ⟨p,b,c,d,hitsEvery A q r _ s c d,i,n,fall _ q _ g i u' h' m⟩
theorem settling (w : boundedWO) (z : RC Prop) (u : g)
    (l : ∀ x, A x → ordered (closedCut r x)) (t : transitive q)
    (s : positional A q r) (k : RC σ) (j : limits A q (guards g))
    (e : limits A q (missed (allAt σ) g)) (v : □ (transitive r))
    (m : persistent g r) (a : ∀ x, A x → □ (A x)) :
    ∃ p B, guards g p ∧ large A q r g B ∧
      (∀ x, B x → □ (B x)) ∧ □ (∀ x, B x → later p (pins p P x)) := by
  obtain ⟨p,b,d⟩ := richField A q r g _ w z (request A P) u l t s k j e v m a
  exact ⟨p,_,b,d,fun x => persists A r _ p x a,
    nec% (show ∀ x, inside A r (signed P) p x → later p (pins p P x)
      from fun x => pinsAll A r p x P)⟩

#classicism_check keepsPart forward activate one persists before fixed request pinsAt pinsAll richField settling
#classicism_types keepsPart forward activate one persists before fixed request pinsAt pinsAll richField settling
end Classicism.SettledField
