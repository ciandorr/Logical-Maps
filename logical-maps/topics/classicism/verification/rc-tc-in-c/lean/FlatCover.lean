import QuotientCover
namespace Classicism.FlatCover
open Heights Uniform RegularNames FinHist Switches NameTests QuotientCover
set_option linter.unusedSectionVars false
variable {α : Type} [Ty α] (g : Prop)
variable (K : Pred (Pred α) → Pred (Pred α)) (A P : Pred (Pred α)) (X : Pred α)
def gap (Y : Pred α) := A Y ∧ ¬hits coex P Y
def blend (i : α) := ∃ Y, K (gap A P) Y ∧ Y i
theorem full (h : choice K) (t : P (blend K A P)) : covers coex A P := by
  intro Y a
  em_cases k : hits coex P Y
  · exact k
  · obtain ⟨Z,b,r,l⟩ := h (gap A P)
    have d := l ⟨Y,a,k⟩
    have w : coex Z (blend K A P) := by
      intro i
      refine ⟨fun v => ⟨Z,b,v⟩,?_⟩
      rintro ⟨U,m,n⟩
      exact (r _ m) ▸ n
    exact False.elim (d.2 ⟨_,w,t⟩)
theorem blocked (h : choice K) (a : ¬covers coex A P) :
    ¬hits coex P (blend K A P) := by
  obtain ⟨Z,b,r,l⟩ := h (gap A P)
  have v : ∃ Y, gap A P Y := by
    em_cases k : ∃ Y, gap A P Y
    · exact k
    · apply False.elim
      apply a
      intro Y z
      em_cases y : hits coex P Y
      · exact y
      · exact False.elim (k ⟨Y,z,y⟩)
  rintro ⟨W,w,d⟩
  apply (l v).2
  refine ⟨W,fun i => Iff.trans ?_ (w i),d⟩
  refine ⟨fun e => ⟨Z,b,e⟩,?_⟩
  rintro ⟨U,m,n⟩
  exact (r _ m) ▸ n
theorem enough (k : later g (choice K)) :
    later g (P (blend K A P) → covers coex A P) :=
  mpG (carry (nec% (full K A P))) k
theorem weak (k : later g (choice K)) : qwi g coex A :=
  fun Q l => mpG (enough g K A Q k) (l _)
theorem onePoint (u : g) (k : later g (choice K)) : qtest g coex A :=
  fun Q l => liftFirm (enough g K A Q k) (now u l _)
theorem all (k : later g (choice K)) : qpack g coex A :=
  mpG (mpG (carry (nec% (onePoint g K A))) (trueThere g)) (again k)
theorem oneClass (v : ¬vicinity) (k : later g (choice K))
    (d : ∀ Y, coex Y X → later g (P Y)) : later g (covers coex A P) :=
  weak g K A k P (fun Y => spread X Y (fun Z => later g (P Z)) v (fun _ => bare) d)
theorem oneClassFirm (v : ¬vicinity) (k : later g (choice K))
    (d : ∀ Y, coex Y X → firm g (P Y)) : firm g (covers coex A P) :=
  liftFirm (enough g K A P k)
    (spread X _ (fun Z => firm g (P Z)) v (fun _ => bare) d)

def excluded (Y : Pred α) := later g (¬hits coex P Y)
theorem reject (k : later g (choice K)) (m : later g (¬covers coex A P)) :
    excluded g P (blend K A P) := mpG (mpG (carry (nec% (blocked K A P))) k) m
theorem stay (Y : Pred α) (a : excluded g P Y) : later g (excluded g P Y) := again a
theorem free (u : g) (v : ¬vicinity) (k : later g (choice K))
    (m : later g (¬covers coex A P)) : ∃ Y, coex Y X ∧ poss g (excluded g P Y) := by
  have z : ∀ Y, ¬poss g (excluded g P Y) → □ (¬poss g (excluded g P Y)) := by
    intro Y n
    exact modal_K _ _ (nec% (show later g (¬excluded g P Y) → ¬poss g (excluded g P Y)
      from fun a b => b a)) (bare (byPoss n))
  exact openDense X (blend K A P) (fun Y => poss g (excluded g P Y)) v z
    (here u (reject g K A P k m))

#classicism_check full blocked enough weak onePoint all oneClass oneClassFirm reject stay free
#classicism_types full blocked enough weak onePoint all oneClass oneClassFirm reject stay free
end Classicism.FlatCover
