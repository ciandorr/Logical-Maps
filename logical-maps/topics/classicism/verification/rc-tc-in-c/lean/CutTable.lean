import StageLabels
namespace Classicism.CutTable
open PersistentChain Simultaneous StageLabels
set_option linter.unusedSectionVars false
variable {σ : Type} [Ty σ] (g : Prop)
variable (R : σ → σ → Prop) (K : (σ → Prop) → σ → Prop)
def works := g ∧ equivR R ∧ chooses R K ∧ ¬ TCFor R
def entry (d a : Stage σ) (x : σ) := label g R K a x ∧ lt a d
def table (d : Stage σ) (x y : σ) :=
   ∃ a b, entry g R K d a x ∧ entry g R K d b y ∧ le a b
def strict (P : σ → σ → Prop) (x y : σ) := P x y ∧ ¬ P y x
def maps (P Q L : σ → σ → Prop) :=
   (∀ x, P x x → ∃ y, Q y y ∧ L x y) ∧
     ∀ x x' y y', strict P x x' → L x y → L x' y' → strict Q y y'
def embeds (P Q : σ → σ → Prop) := ∃ L, maps P Q L

theorem get (h : works g R K) {d a : Stage σ} (k : chain g a) (w : lt a d) :
    ∃ x, entry g R K d a x := by
  obtain ⟨x,m⟩ := existsLabel g R K h.1 h.2.1 h.2.2.1 h.2.2.2 a k
  exact ⟨x,m,w⟩
theorem diag {d : Stage σ} {x : σ} :
    table g R K d x x ↔ ∃ a, entry g R K d a x :=
  ⟨fun h => h.elim fun a k => k.elim fun _ l => ⟨a,l.1⟩,
    fun h => h.elim fun a k => ⟨a,a,k,k,refl a⟩⟩
theorem atPair {d a b : Stage σ} {x y : σ} (j : entry g R K d a x) (k : entry g R K d b y) :
    table g R K d x y ↔ le a b := by
  constructor
  · rintro ⟨s,t,h,u,v⟩
    rw [oneStage g R K h.1 j.1,oneStage g R K u.1 k.1] at v
    exact v
  · exact fun l => ⟨a,b,j,k,l⟩
theorem reflect {d a b : Stage σ} {x y : σ} (j : entry g R K d a x) (k : entry g R K d b y) :
    strict (table g R K d) x y ↔ lt a b :=
  ⟨fun h => ⟨(atPair g R K j k).mp h.1,fun s => h.2 ((atPair g R K k j).mpr s)⟩,
   fun h => ⟨(atPair g R K j k).mpr h.1,fun s => h.2 ((atPair g R K k j).mp s)⟩⟩

variable (S : σ → σ → Prop) (J : (σ → Prop) → σ → Prop)
theorem noDrop (h : works g R K) {d c : Stage σ} (z : chain g c) (l : lt c d) :
    ¬ embeds (table g R K d) (table g S J c) := by
  rintro ⟨L,u,v⟩
  let Y := fun a => ∃ x y b, entry g R K d a x ∧ entry g S J c b y ∧ L x y ∧ lt b a
  obtain ⟨x,j⟩ := get g R K h z l
  obtain ⟨y,m,i⟩ := u x ((diag g R K).mpr ⟨c,j⟩)
  obtain ⟨b,t⟩ := (diag g S J).mp m
  have p : Y c := ⟨x,y,b,j,t,i,t.2⟩
  obtain ⟨a,⟨x',y',w,r,s,e,f⟩,n⟩ := woM _ _ (steps g) Y (by
    rintro _ ⟨_,_,_,q,_⟩
    exact q.1.1) c p
  have q : lt w d := ⟨trans f.1 r.2.1,fun o => f.2 (trans r.2.1 o)⟩
  obtain ⟨k,dk⟩ := get g R K h s.1.1 q
  obtain ⟨o,ho,vo⟩ := u k ((diag g R K).mpr ⟨w,dk⟩)
  obtain ⟨t',dt⟩ := (diag g S J).mp ho
  have small := (reflect g S J dt s).mp (v _ _ _ _ ((reflect g R K dk r).mpr f) vo e)
  exact f.2 (n w ⟨k,o,t',dk,dt,vo,small⟩)
theorem sameMaps {P Q : σ → σ → Prop} (k : ∀ x y, P x y ↔ Q x y) : embeds P Q := by
  refine ⟨fun x y => x = y,fun x h => ⟨x,(k x x).mp h,rfl⟩,?_⟩
  rintro x y _ _ h rfl rfl
  exact ⟨(k _ _).mp h.1,fun m => h.2 ((k _ _).mpr m)⟩
theorem distinguish (h : works g R K) {d c : Stage σ} (z : chain g c) (l : lt c d) :
    ¬ ∀ x y, table g R K d x y ↔ table g S J c x y :=
  fun v => noDrop g R K S J h z l (sameMaps v)

#classicism_check get diag atPair reflect noDrop sameMaps distinguish
#classicism_types get diag atPair reflect noDrop sameMaps distinguish
end Classicism.CutTable
