import RibbonCache

/-!
# Rolling the current rectangle back to its most recent portal
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

open Survey

namespace Survey

def rewind (f : Survey) (r : Nat) (tag : Fin 4) : Beacon :=
  let d := f.bearing tag
  let q := if 47≤r then d.right else d
  ⟨q, f q - forward r - 8, f q.left - lateral r - 7⟩

private theorem back (q : Direction) (r : Nat) :
    (if 47≤r then (trail q r).right else trail q r)=q := by
  unfold trail
  split
  · cases q <;> rfl
  rfl

end Survey

variable {s : State} {a b c d : Int} {t i : Nat}

theorem EndPanel.cache_frame (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (hi : i<104) :
    let q := (run s (t+417)).dir
    let f := survey s a b c d (t+417+i)
    let f₀ := survey s a b c d (t+417)
    f.bearing (cache s a b c d (t+417+i))=trail q i ∧
      f q=f₀ q+forward i ∧ f q.left=f₀ q.left+lateral i := by
  dsimp only
  induction i with
  | zero =>
    rw [Nat.add_zero]
    refine ⟨hit h.zero_mark,?_,?_⟩
    · rw [show forward 0=0 by decide,Int.add_zero]
    rw [show lateral 0=0 by decide,Int.add_zero]
  | succ i ih =>
    have hl : i<103 := by omega
    obtain ⟨hu,hx,hy⟩ := ih (by omega)
    have ht := h.interior proof hs hw hl
    rw [←Nat.add_assoc]
    by_cases hm : record s a b c d (t+417+i)=true
    · have he := Survey.step (ht.mp hm) (run s (t+417)).dir
      dsimp only at he
      rw [hit hm,Survey.advance hm,Survey.advance hm,h.incoming proof hs hw hl hm,hx,hy,
        he.2.1,he.2.2,Int.add_assoc,Int.add_assoc]
      exact ⟨he.1,rfl,rfl⟩
    have he := flat (fun e => hm (ht.mpr e)) (run s (t+417)).dir
    obtain ⟨hf,hc⟩ := quiet (Bool.eq_false_iff.mpr hm)
    rw [hf,hc,he.1,he.2.1,he.2.2]
    exact ⟨hu,hx,hy⟩

theorem EndPanel.rewind_eq (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (hi : i<104) :
    (survey s a b c d (t+417+i)).rewind i (cache s a b c d (t+417+i)) =
      readSurvey s a b c d (t+417) := by
  obtain ⟨hu,hx,hy⟩ := h.cache_frame proof hs hw hi
  have hh := Survey.direction h.zero_mark
  rw [show t+416+1=t+417 by omega] at hh
  rw [rewind,readSurvey,recover,show t+417-1=t+416 by omega,hh,hu]
  rw [Survey.back,hx,hy,Int.add_sub_cancel,Int.add_sub_cancel]

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.cache_frame
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.rewind_eq
