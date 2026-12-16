import SignTraceHint

/-!
# An executable factor transducer in both directions

Before first contact, change each bit by the global XOR c.
At contact, switch to absolute pose simulation. The known
source reference and observed bit then determine the true turn.
-/

namespace LangtonsAnt.SignTrace

def trace (R Q : Board) : Pose → Block → Block
  | _,[] => []
  | v,b::w => (interpret R v b ^^ Q v.1)::trace R Q (advance R v b) w

def render (R Q : Board) (c : Bool) : Hint → Block → Block
  | none,w => w.map fun b => b ^^ c
  | some (0,v),w => trace R Q v w
  | some (_+1,_),[] => []
  | some (i+1,v),b::w => (b ^^ c)::render R Q c (some (i,v)) w

variable {X : List Point} {s t : State} {R Q : Board} {a b n i : Nat} {c : Bool}

theorem rolling (R Q : Board) (s : State) (a n : Nat) :
    trace R Q (view s a) (word R s a n)=word Q s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [word,trace,turned,next,ih]
    rfl

theorem shift (R Q : Board) (c b : Bool) (h : Hint) (w : Block) :
    render R Q c (bump h) (b::w)=(b ^^ c)::render R Q c h w := by
  cases h with
  | none => simp [bump,render]
  | some kv => obtain ⟨_,_⟩ := kv;rfl

theorem translated (h : Apart R Q X c) (s : State) (a n : Nat) :
    render R Q c (hint X s a n) (word R s a n)=word Q s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [hint]
    split
    · rw [render,rolling]
    rename_i hx
    rw [word,word,shift,outside h hx,ih]

theorem back (h : Apart R Q X c) (s : State) (a n : Nat) :
    render Q R c (hint X s a n) (word Q s a n)=word R s a n :=
  translated (reverse h) s a n

theorem exact (h : Apart R Q X c) (hi : i<n) :
    (render R Q c (hint X s a n) (word R s a n))[i]?
      =some (signal Q s (a+i)) := by
  rw [translated h,List.getElem?_eq_getElem (by rw [length];exact hi),letter hi]

theorem ambiguity (h : Apart R Q X c) (he : hint X s a n=hint X t b n) :
    word R s a n=word R t b n ↔ word Q s a n=word Q t b n := by
  constructor
  · intro hw
    rw [←translated h s,←translated h t,he,hw]
  intro hw
  rw [←back h s,←back h t,he,hw]

end LangtonsAnt.SignTrace
