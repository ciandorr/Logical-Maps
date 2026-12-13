import QuotientBlocks
namespace Classicism.ProfileCell
open FutureRec Blocks MaskTest LexOrder OrderedCovers PersistentChain CurrentRec CoverLift
set_option linter.unusedSectionVars false
variable {σ ι β : Type} [Ty σ] [Ty ι] [Ty β]
variable (E : σ → D σ) (T : D σ) (A : D ι) (q : ι → D ι) (B : D β)
    (F : σ → D β)
def matchOn (P Q : D β) := ∀ b, B b → (P b ↔ Q b)
def cell (P : D β) (x : σ) := T x ∧ matchOn B P (F x)
def sliced := ∀ P, doable E (cell T B F P)
def satCell (P : D β) (x : σ) := ∃ y, cell T B F P y ∧ E y x
def fresh (i : ι) (M : History ι β) (x : σ) :=
    T x ∧ ¬∃ j, A j ∧ q j i ∧ satCell E T B F (M j) x
theorem room (e : equivR E) (r : RC (D σ)) (o : wo A q)
    (n : ¬doable E T) (s : sliced E T B F) (i : ι) (M : History ι β) :
    ∃ x, fresh E T A q B F i M x := by
  em_cases d : ∃ x, fresh E T A q B F i M x
  · exact d
  · apply False.elim
    apply n
    apply combine E A T (fun j => satCell E T B F (M j)) e r ⟨q,o⟩
    · intro x h
      em_cases u : ∃ j, A j ∧ q j i ∧ satCell E T B F (M j) x
      · obtain ⟨j,b,_,k⟩ := u
        exact ⟨j,b,k⟩
      · exact False.elim (d ⟨x,h,u⟩)
    · intro j _
      obtain ⟨Y,h,k⟩ := s (M j)
      refine ⟨Y,h,?_⟩
      rintro x ⟨y,u,v⟩
      obtain ⟨z,l,m⟩ := k y u
      exact ⟨z,l,e.2.2 z y x m v⟩
def eqCut (i : ι) (V M : History ι β) :=
    ∀ j, A j → q j i → matchOn B (V j) (M j)
def sectionAt (i : ι) (G : D (History ι β)) :=
    ∀ V, ∃ M, G M ∧ eqCut A q B i V M ∧
        ∀ N, G N → eqCut A q B i V N → N = M
def hasSections := ∀ i, A i → ∃ G, sectionAt A q B i G
variable (L : D (D (History ι β)) → D (D (History ι β)))
    (K : D σ → D σ)
def chosen (i : ι) (M : History ι β) :=
    ∃ G, L (sectionAt A q B i) G ∧ G M
theorem normalize (a : hasSections A q B) (l : Selector L) (i : ι) (h : A i)
    (V : History ι β) :
    ∃ M, chosen A q B L i M ∧ eqCut A q B i V M ∧
      ∀ N, chosen A q B L i N → eqCut A q B i V N → N = M := by
  obtain ⟨G,g,b,t⟩ := l _ (a i h)
  obtain ⟨M,d,v,u⟩ := g V
  refine ⟨M,⟨G,b,d⟩,v,?_⟩
  rintro N ⟨G',p,w⟩ k
  exact u N (t G' p ▸ w) k
def matrix (H : History ι σ) (j : ι) (b : β) := ∃ y, H j y ∧ F y b
def rule (i : ι) (H : History ι σ) (x : σ) :=
    ∃ M, chosen A q B L i M ∧ eqCut A q B i (matrix F H) M ∧
      K (fresh E T A q B F i M) x
theorem locality : Local q A (rule E T A q B F L K) := by
  rintro i _ H J a x ⟨M,h,u,v⟩
  refine ⟨M,h,?_,v⟩
  intro j b r y t
  apply Iff.trans _ (u j b r y t)
  constructor
  · rintro ⟨z,k,p⟩
    exact ⟨z,(a j b r z).mpr k,p⟩
  · rintro ⟨z,k,p⟩
    exact ⟨z,(a j b r z).mp k,p⟩
def separates (H : History ι σ) :=
    (∀ i, A i → ∃ x, H i x ∧ T x ∧ ∀ y, H i y → y = x) ∧
    ∀ j i, A j → A i → q j i → ∀ y x, H j y → H i x → ¬E y x
def tooLong := ¬∃ H, separates E T A q H

theorem sequenceExists (e : equivR E) (r : RC (D σ)) (o : wo A q)
    (n : ¬doable E T) (s : sliced E T B F) (a : hasSections A q B)
    (l : Selector L) (k : Selector K) : ∃ H, separates E T A q H := by
  let H := series q A (rule E T A q B F L K)
  have d := solve q A (rule E T A q B F L K) o.1 o.2.2 (locality E T A q B F L K)
  have h : ∀ i, A i → ∃ x, H i x ∧ T x ∧ ∀ y, H i y → y = x := by
    intro i b
    obtain ⟨M,c,v,u⟩ := normalize A q B L a l i b (matrix F H)
    obtain ⟨x,m,p,t⟩ := k _ (room E T A q B F e r o n s i M)
    refine ⟨x,(d i b x).mpr ⟨M,c,v,p⟩,m.1,?_⟩
    intro y f
    obtain ⟨N,g,w,z⟩ := (d i b y).mp f
    have yv := u N g w
    subst N
    exact t y z
  refine ⟨H,h,?_⟩
  intro j i b u v y x f m z
  obtain ⟨M,_,p,t⟩ := (d i u x).mp m
  obtain ⟨x',a',_,t'⟩ := k _ (room E T A q B F e r o n s i M)
  have w := t' x t
  subst x'
  obtain ⟨y',_,c',p'⟩ := h j b
  have w' := p' y f
  subst y'
  apply a'.2
  refine ⟨j,b,v,y,⟨c',?_⟩,z⟩
  intro a ta
  apply Iff.trans (p j b v a ta).symm
  constructor
  · rintro ⟨y',l',t''⟩
    exact p' y' l' ▸ t''
  · exact fun q' => ⟨y,f,q'⟩
theorem concentrate (e : equivR E) (r : RC (D σ)) (o : wo A q)
    (n : ¬doable E T) (w : tooLong E T A q) (a : hasSections A q B)
    (l : RC (D (History ι β))) (k : RC σ) :
    ∃ P, ¬doable E (cell T B F P) := by
  em_cases m : ∃ P, ¬doable E (cell T B F P)
  · exact m
  · have s : sliced E T B F := by
      intro P
      em_cases t : doable E (cell T B F P)
      · exact t
      · exact False.elim (m ⟨P,t⟩)
    obtain ⟨L,h⟩ := hasSelector l
    obtain ⟨K,b⟩ := hasSelector k
    exact False.elim (w (sequenceExists E T A q B F L K e r o n s a h b))

#classicism_check room normalize locality sequenceExists concentrate
#classicism_types room normalize locality sequenceExists concentrate
end Classicism.ProfileCell
