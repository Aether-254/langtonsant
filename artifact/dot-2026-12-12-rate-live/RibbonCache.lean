import RibbonIncoming

/-!
# A two-bit streaming cache and the offsets inside a period
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

/-- A record samples the frame at departure, not after arrival. If the
bit is false retain the old two-bit state. -/
def update (f : Survey) (hit : Bool) (old : Fin 4) := if hit then f.stamp else old

def cache (s : State) (a b c d : Int) : Nat → Fin 4
  | 0 => 0
  | n+1 => update (survey s a b c d n) (record s a b c d n) (cache s a b c d n)

def trail (q : Direction) (r : Nat) := if 47≤r then q.left else q

def forward (r : Nat) : Int := if 14≤r then 1 else 0

def lateral (r : Nat) : Int := if 57≤r then 2 else if 47≤r then 1 else 0

variable {s : State} {a b c d : Int} {t : Nat}

theorem hit (h : record s a b c d t=true) :
    (survey s a b c d (t+1)).bearing (cache s a b c d (t+1))=(run s (t+1)).dir := by
  rw [cache,update,h,ite_eq_left rfl]
  exact direction h

theorem quiet (h : record s a b c d t=false) :
    survey s a b c d (t+1)=survey s a b c d t ∧
    cache s a b c d (t+1)=cache s a b c d t := by
  refine ⟨?_,by rw [cache,update,h,ite_eq_right Bool.false_ne_true]⟩
  funext q
  have hh : ¬ front s a b c d q t < along q (run s (t+1)).pos := by
    intro hh
    rw [mark.mpr ⟨q,hh⟩] at h
    contradiction
  unfold survey
  rw [front_step]
  omega

theorem flat {i : Nat} (h : ¬(i=13 ∨ i=46 ∨ i=56)) (q : Direction) :
    trail q (i+1)=trail q i ∧ forward (i+1)=forward i ∧ lateral (i+1)=lateral i := by
  have a : 14≤i+1 ↔ 14≤i := by omega
  have b : 47≤i+1 ↔ 47≤i := by omega
  have c : 57≤i+1 ↔ 57≤i := by omega
  simp only [trail,forward,lateral,a,b,c,and_self]

theorem step {i : Nat} (h : i=13 ∨ i=46 ∨ i=56) (q : Direction) :
    let d := if i=13 then q else q.left
    d=trail q (i+1) ∧
    forward (i+1)=forward i+(if d=q then 1 else 0) ∧
    lateral (i+1)=lateral i+(if d=q.left then 1 else 0) := by
  rcases h with rfl|rfl|rfl <;> cases q <;> decide

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.hit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.quiet
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.flat
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.step
