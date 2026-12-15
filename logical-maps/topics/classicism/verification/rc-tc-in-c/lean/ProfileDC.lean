import ProfileCell
namespace Classicism.ProfileDC
open FutureRec Blocks MaskTest LexOrder PersistentChain CurrentRec CoverLift
open ProfileCell SetChoices
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → D σ) (T : D σ) (A : D ι) (q : ι → D ι)
    (B : D β) (F : σ → D β)
variable (L : D (D (History ι β)) → D (D (History ι β)))
    (K : D (D β) → D (D β)) (U : ι → History ι β → D (D β))
def step (i : ι) (H : History ι β) (b : β) :=
    ∃ M, chosen A q B L i M ∧ eqCut A q B i H M ∧ ∃ P, K (U i M) P ∧ P b
theorem useEarlier : Local q A (step A q B L K U) := by
  rintro i _ H J h b ⟨M,f,v,w⟩
  refine ⟨M,f,?_,w⟩
  intro j a r y u
  exact (h j a r y).symm.trans (v j a r y u)
theorem done (s : hasSections A q B) (l : Selector L) (k : Selector K)
    (d : SetChoices.respects q A B U) (b : possible A U) (i : ι) (a : A i)
    (H : History ι β) (h : good (step A q B L K U) H i) : U i H (H i) := by
  obtain ⟨M,f,v,w⟩ := normalize A q B L s l i a H
  obtain ⟨P,t,m,n⟩ := k _ (b i a M)
  apply d i a M H (fun j c r y u => (v j c r y u).symm) P _ _ t
  intro y _
  constructor
  · exact fun g => (h y).mpr ⟨M,f,v,P,m,g⟩
  · intro g
    obtain ⟨N,f',v',Q,m',g'⟩ := (h y).mp g
    have z := w N f' v'
    subst N
    exact n Q m' ▸ g'
theorem fromSections (s : hasSections A q B) (o : wo A q)
    (r : RC (D (History ι β))) (c : RC (D β)) : setDC q A B := by
  intro V d b
  obtain ⟨G,l⟩ := hasSelector r
  obtain ⟨R,k⟩ := hasSelector c
  have u := solve q A (step A q B G R V) o.1 o.2.2 (useEarlier A q B G R V)
  exact ⟨_,fun i a => done A q B G R V s l k d b i a _ (u i a)⟩
def demand (i : ι) (H : History ι β) (Y : D β) :=
    ∃ x, fresh E T A q B F i H x ∧ same B Y (F x)
theorem respectsDemand : SetChoices.respects q A B (demand E T A q B F) := by
  rintro i _ H J v X Y u ⟨x,⟨t,h⟩,w⟩
  refine ⟨x,⟨t,?_⟩,fun b a => (u b a).symm.trans (w b a)⟩
  rintro ⟨j,a,r,y,⟨l,m⟩,f⟩
  exact h ⟨j,a,r,y,⟨l,fun b d => (v j a r b d).trans (m b d)⟩,f⟩

def accepted (H : History ι β) (i : ι) (x : σ) :=
    fresh E T A q B F i H x ∧ same B (H i) (F x)
theorem extract (H : History ι β) (v : doneAt A (demand E T A q B F) H)
    (rc : RC σ) : ∃ J, separates E T A q J := by
  obtain ⟨R,s⟩ := hasSelector rc
  let J := accepted E T A q B F H
  refine ⟨fun i x => J i x ∧ R (J i) x,?_,?_⟩
  · intro i a
    obtain ⟨x,h,u,w⟩ := s (J i) (v i a)
    exact ⟨x,⟨h,u⟩,h.1.1,fun y p => w y p.2⟩
  · intro j i a _ r y x h p d
    exact p.1.1.2 ⟨j,a,r,y,⟨h.1.1.1,h.1.2⟩,d⟩
theorem failDC (o : wo A q) (e : equivR E) (r : RC (D σ)) (k : RC σ)
    (n : ¬doable E T) (w : tooLong E T A q) (s : sliced E T B F) :
    ¬setDC q A B := by
  intro d
  have b : possible A (demand E T A q B F) := by
    intro i _ H
    obtain ⟨x,h⟩ := room E T A q B F e r o n s i H
    exact ⟨F x,x,h,selfSame B _⟩
  obtain ⟨H,h⟩ := d _ (respectsDemand E T A q B F) b
  exact w (extract E T A q B F H h k)
variable (V : ι → History ι σ → D σ)
def reads (H : History ι β) (j : ι) (x : σ) := same B (H j) (F x)
def separatesPoints := ∀ x y, same B (F x) (F y) → x = y
def wants (i : ι) (H : History ι β) (P : D β) :=
    ∃ x, V i (reads B F H) x ∧ same B P (F x)
theorem readEq (Y Z : D β) (v : same B Y Z) (x : σ) :
    same B Y (F x) ↔ same B Z (F x) :=
  ⟨fun a b d => (v b d).symm.trans (a b d),fun a b d => (v b d).trans (a b d)⟩
theorem fromPower (u : separatesPoints B F) (s : setDC q A B) : DC q A σ := by
  intro W l t
  have r : SetChoices.respects q A B (wants B F W) := by
    rintro i a H J f P Q b ⟨x,h,g⟩
    exact ⟨x,l i a _ _ (fun j c d => readEq B F _ _ (f j c d)) x h,
      fun y c => (b y c).symm.trans (g y c)⟩
  have m : possible A (wants B F W) := by
    intro i a H
    obtain ⟨x,h⟩ := t i a (reads B F H)
    exact ⟨F x,x,h,selfSame B _⟩
  obtain ⟨H,h⟩ := s _ r m
  refine ⟨reads B F H,?_⟩
  intro i a
  obtain ⟨x,k,p⟩ := h i a
  have z : ∀ y, reads B F H i y → y = x :=
    fun y g => u y x (fun b d => (g b d).symm.trans (p b d))
  exact ⟨⟨x,p,z⟩,fun y g => (z y g).symm ▸ k⟩

#classicism_check useEarlier done fromSections respectsDemand extract failDC readEq fromPower
#classicism_types useEarlier done fromSections respectsDemand extract failDC readEq fromPower
end Classicism.ProfileDC
