import DiagonalPassage

/-!
# Local corner traffic before the second diagonal record

Use a blank exposed pair with its head initially behind the western neighbours
of both rims. This is a local hypothesis on the starting coordinate; it is not
an extra assumption on the colours of any columns west of the original cut.
-/
namespace LangtonsAnt.DiagonalLedger

variable {s : State} {X B : Int} {r n t i : Nat} {p : Point} {d : Direction}

def back (p : Point) : Direction → Point
  | .east => move p .west
  | .west => move p .east
  | .south => move p .north
  | .north => move p .south

def porch (X B : Int) (k : Nat) : Point := move (port X B k) .west

theorem porch_level (X B : Int) (k : Nat) : level (porch X B k)=2*X-B-1 := by
  simp [level,porch,move,port];omega

theorem porch_weight (X B : Int) (k : Nat) : weight (porch X B k)=B+2*(k:Int)-1 := by
  simp [weight,porch,move,port];omega

theorem pred_at (hs : s.pos≠p) (h : (run s t).pos=p) (he : (run s t).dir=d) :
    ∃ u, t=u+1 ∧ (run s u).pos=back p d := by
  cases t with
  | zero => exact (hs h).elim
  | succ t =>
    refine ⟨t,rfl,?_⟩
    change move (run s t).pos (run s (t+1)).dir=p at h
    rw [he] at h
    rw [←h]
    cases d <;> simp [back,move]

theorem outgoing_count (s : State) (n : Nat) (p : Point) (d : Direction) :
    tally s (outgoing p d) n + incoming (move p d) d s =
      tally s (incoming (move p d) d) n + incoming (move p d) d (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : outgoing p d (run s n)=incoming (move p d) d (run s (n+1)) := by
      by_cases he : (run s (n+1)).dir=d
      · have hm : (run s (n+1)).pos=move p d ↔ (run s n).pos=p := by
          change move (run s n).pos (run s (n+1)).dir=move p d ↔ _
          rw [he];cases d <;> simp [move,Prod.ext_iff]
        change (if (run s n).pos=p ∧ (run s (n+1)).dir=d then 1 else 0)=_
        simp only [incoming,hm,he]
      change (if (run s n).pos=p ∧ (run s (n+1)).dir=d then 1 else 0)=_
      simp only [incoming,he,and_false,↓reduceIte]
    rw [tally,tally,h]
    omega

theorem tally_le {f g : State → Nat}
    (h : ∀ i, i<n → f (run s i)≤g (run s i)) : tally s f n≤tally s g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally,tally];exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem tally_appears {f : State → Nat} (h : 0<tally s f n) :
    ∃ i, i<n ∧ 0<f (run s i) ∧ tally s f i=0 := by
  induction n with
  | zero => simp [tally] at h
  | succ n ih =>
    rw [tally] at h
    by_cases h' : 0<tally s f n
    · obtain ⟨i,hi,hp,hz⟩ := ih h'
      exact ⟨i,by omega,hp,hz⟩
    exact ⟨n,by omega,by omega,by omega⟩

theorem unseen (h : tally s (atSite p) n=0) : (run s n).board p=s.board p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally] at h
    have hn : p ≠ (run s n).pos := by
      intro he
      simp [atSite,←he] at h
    change flip (run s n).board (run s n).pos p=_
    rw [flip_other _ hn]
    exact ih (by omega)

theorem hit_pos (h : (run s t).pos=p) (ht : t<n) : 0<tally s (atSite p) n := by
  have h' := tally_mono s (atSite p) ht
  rw [tally,show atSite p (run s t)=1 by simp [atSite,h]] at h'
  omega

theorem Passage.vertical (w : Passage s X B r n) (k : Nat)
    (h : (run s t).pos=porch X B k) :
    (run s t).dir=.north ∨ (run s t).dir=.south := by
  have ha := w.pair.aligned.trans (axisParity_run s t).symm
  unfold axisParity at ha
  rw [h,porch_weight] at ha
  cases he : (run s t).dir <;> rw [he] at ha <;>
    simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte] at ha <;> (simp <;> omega)

theorem Passage.rim_white (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (hr : weight p=B ∨ weight p=B+2*(r:Int))
    (hl : level p=2*X-B-2) (hi : t<n) (h : (run s t).pos=p) :
    (run s t).board p=false := by
  have he := w.pair.aligned.trans (axisParity_run s t).symm
  unfold axisParity at he
  rw [h] at he
  have hh : (run s t).dir=.east ∨ (run s t).dir=.west := by
    cases hd : (run s t).dir <;> rw [hd] at he <;>
      simp only [Direction.horizontal,Bool.false_eq_true,↓reduceIte] at he <;> (simp <;> omega)
  cases t with
  | zero =>
    change s.pos=p at h
    rw [h] at hs;omega
  | succ t =>
    obtain ⟨lo,up⟩ := w.band t (by omega)
    obtain ⟨lo',up'⟩ := w.band (t+2) hi
    have hm : move (run s t).pos (run s (t+1)).dir=p := h
    cases hb : (run s (t+1)).board p with
    | false => rfl
    | true =>
      rcases hh with hd|hd <;>
        rw [hd] at hm <;>
        simp only [show t+2=t+1+1 from rfl,run_succ s (t+1),step,h,hd,hb,turn,Direction.left,↓reduceIte] at lo' up' <;>
        rw [←hm] at lo' up' hr <;>
        simp only [move,weight] at lo up lo' up' hr <;> omega

theorem Passage.rim_once (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (hr : weight p=B ∨ weight p=B+2*(r:Int))
    (hl : level p=2*X-B-2) : tally s (atSite p) n≤1 := by
  have h := tally_ink (s:=s) (p:=p) (n:=n) (fun _ ht => w.rim_white hs hr hl ht)
  have := ink_le (run s n) p
  omega

#print axioms Passage.rim_once
end LangtonsAnt.DiagonalLedger
