import Heights
namespace Classicism.Simultaneous
open PersistentChain Heights
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ]
abbrev Code (σ : Type) := (σ → σ → Prop) → ((σ → Prop) → σ → Prop) → σ → Prop
abbrev Stage (σ : Type) := Code σ → Prop
def event (σ : Type) := ∃ R : σ → σ → Prop, ∃ K, equivR R ∧ chooses R K ∧ ¬ TCFor R

theorem start (e : ∃ R : σ → σ → Prop, equivR R ∧ ¬ TCFor R) (rc : RCAt σ) :
    event σ := by
  obtain ⟨R,h,n⟩ := e
  have ne : ∃ x : σ, x = x := by
    em_cases k : ∃ x : σ, x = x
    · exact k
    · exact False.elim (n ⟨fun _ => False,fun x => False.elim (k ⟨x,rfl⟩)⟩)
  obtain ⟨K,v⟩ := getChoice R ne rc
  exact ⟨R,K,h,v,n⟩

variable (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
def tag (x : σ) : Code σ := fun S L y => S = R ∧ L = K ∧ y = x
theorem tagInj {S : σ → σ → Prop} {L : (σ → Prop) → σ → Prop} {x y : σ}
    (h : tag R K x = tag S L y) : R = S ∧ K = L ∧ x = y := by
  have t : tag R K x R K x := ⟨rfl,rfl,rfl⟩
  rw [h] at t
  exact t
def part (B : Stage σ) := fun x => B (tag R K x)
variable (g : Prop)
def good (B : Stage σ) := (∀ S L, PT S (part S L B)) ∧ (∀ z, B z → g)
def dom (B : Stage σ) := □ (good g B)
def advance (B : Stage σ) : Stage σ := fun z =>
  B z ∨ ∃ S L x, z = tag S L x ∧ extra S g L (part S L B) x

theorem restrictStep (B : Stage σ) (x : σ) :
    part R K (advance g B) x ↔ nextStep R g K (part R K B) x := by
  constructor
  · rintro (h|⟨S,L,y,h,k⟩)
    · exact Or.inl h
    · obtain ⟨rfl,rfl,rfl⟩ := tagInj R K h
      exact Or.inr k
  · rintro (h|k)
    · exact Or.inl h
    · exact Or.inr ⟨R,K,x,rfl,k⟩
theorem partOk (B : Stage σ) (h : good g B) :
    PT R (part R K B) ∧ ∀ x, part R K B x → g :=
  ⟨h.1 R K,fun x => h.2 (tag R K x)⟩
theorem preserve (B : Stage σ) (h : good g B) : good g (advance g B) := by
  constructor
  · intro S L x y hx hy q
    exact (valid S g L _ (partOk S L g B h)).1 x y
      ((restrictStep S L g B x).mp hx) ((restrictStep S L g B y).mp hy) q
  · rintro z (b|⟨_,_,_,_,e⟩)
    · exact h.2 z b
    · exact e.1
theorem steps : Steps (dom (σ := σ) g) (advance g) :=
  fun b h => ⟨modal_K _ _ (nec% (preserve g b)) h,
    nec% (show sub b (advance g b) from fun _ hb => Or.inl hb)⟩
theorem grow (v : event σ) (u : g) (B : Stage σ) (d : dom g B) :
    ¬ le (advance g B) B := by
  obtain ⟨S,L,e,h,n⟩ := v
  intro t
  apply fromNoTC g S L e h n u (part S L B) (modal_K _ _ (nec% (partOk S L g B)) d)
  exact modal_K _ _ (nec% (show sub (advance g B) B →
    sub (nextStep S g L (part S L B)) (part S L B) from
    fun k x p => k _ ((restrictStep S L g B x).mpr p))) t

def chain (B : Stage σ) := M (dom g) (advance g) B
def totalStage : Stage σ := J (dom g) (advance g)

theorem member {B : Stage σ} (h : chain g B) : good g B :=
  box_elim (inside _ _ (steps g) (box_elim h))
theorem totalGood : good (σ := σ) g (totalStage g) := by
  constructor
  · rintro S L x y ⟨a,ha,ax⟩ ⟨b,hb,bx⟩ q
    rcases linearM _ _ (steps g) ha hb with k|k
    · exact (member g hb).1 S L _ _ (box_elim k _ ax) bx q
    · exact (member g ha).1 S L _ _ ax (box_elim k _ bx) q
  · rintro z ⟨a,ha,az⟩
    exact (member g ha).2 z az

theorem jumps (v : event σ) (u : g) :
    ¬ □ (Lub (dom (σ := σ) g) (chain g) (totalStage g)) := by
  intro h
  obtain ⟨d,e⟩ := fixed _ _ (steps g) h
  apply grow g v u _ d
  rw [e]
  exact refl _
theorem advanceBelow {a b : Stage σ} (ha : chain g a) (hb : chain g b) (i : lt a b) :
    le (advance g a) b :=
  (pivots _ _ (steps g) (box_elim hb)).2 _ (box_elim ha) i
theorem carryStrict (c : □ (g → event σ)) {a b : Stage σ}
    (ha : chain g a) (hb : chain g b) (i : lt a b) :
    later g (lt a b) := by
  have f := advanceBelow g ha hb i
  have d : dom g a := inside _ _ (steps g) (box_elim ha)
  exact mpG (mpG (mpG (mpG (mpG (carry (nec% (show
    g → event σ → dom g a → le a b → le (advance g a) b → lt a b from
    fun u v h t w => ⟨t,fun k => grow g v u a h (trans w k)⟩))) (trueThere g)) c)
    (carry (modal_four _ d))) (carry (modal_four _ i.1))) (carry (modal_four _ f))

#classicism_check start tagInj restrictStep partOk preserve steps grow member totalGood jumps advanceBelow carryStrict
#classicism_types start tagInj restrictStep partOk preserve steps grow member totalGood jumps advanceBelow carryStrict
end Classicism.Simultaneous
