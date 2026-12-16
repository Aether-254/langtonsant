import BasinCapeCliff

/-!
# Which way the elbow turns

Use the signed low corner as the reference. For the upper neighbor
the arm is vertical and the leg horizontal. The lower and western
neighbors cannot both be used on a black turn if each can be visited
only once: an earlier white turn would already use one of them.
We do not reflect the dynamics when changing the ordinate sign.
-/
namespace LangtonsAnt.Basin.Cape
open Grid Cone

def arm (q : Bool) (i : Nat) := if q then i+1 else i-1
def leg (q : Bool) (i : Nat) := if q then i-1 else i+1

variable {s : State} {q : Bool} {X y : Int} {i j : Nat}

theorem legs (hi : 0<i) (hp : (run s i).pos=(X,sign q y)) (hm : Mark s q X y)
    (hl : ¬At s q X (y-1)) (hw : ¬At s q (X-1) y) :
    (run s (arm q i)).pos=(X+1,sign q y) ∧
    (run s (leg q i)).pos=(X,sign q (y+1)) := by
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(X,sign q y) := (Gap.came s hi).symm.trans hp
  have hout : (run s (i+1)).pos=move (X,sign q y) (turn (readColor s i) d) :=
    congrArg (fun p => move p (turn (readColor s i) d)) hp
  have hh : (X+sign q y+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s i
    rw [axisParity,hp] at this
    exact this
  have ne (a b) (h : ¬At s q a b) : (run s (i-1)).pos≠(a,sign q b) ∧
      (run s (i+1)).pos≠(a,sign q b) := ⟨fun e => h ⟨_,e⟩,fun e => h ⟨_,e⟩⟩
  have h₀ := ne _ _ hl
  have h₁ := ne _ _ hw
  rw [hout] at h₀ h₁
  cases q <;> simp only [arm,leg,Bool.false_eq_true,ite_false,ite_true,hout] <;>
    cases hd : d <;> cases hc : readColor s i <;>
    simp [hd,hc,Mark,sign,turn,Direction.left,Direction.right,Direction.horizontal,
      move,Prod.ext_iff] at hin h₀ h₁ hm hh ⊢ <;> omega

theorem choice (hi : 0<i) (hp : (run s i).pos=(X,sign q (y+1))) (hm : Mark s q X y) :
    ((run s (arm q i)).pos=(X,sign q y) →
      (run s (leg q i)).pos=(if readColor s i then X-1 else X+1,sign q (y+1))) ∧
    (readColor s i=false →
      (run s (arm q i)).pos=(X,sign q y) ∨ (run s (leg q i)).pos=(X-1,sign q (y+1))) := by
  let d := (run s i).dir
  have hin : move (run s (i-1)).pos d=(X,sign q (y+1)) := (Gap.came s hi).symm.trans hp
  have hout : (run s (i+1)).pos=move (X,sign q (y+1)) (turn (readColor s i) d) :=
    congrArg (fun p => move p (turn (readColor s i) d)) hp
  have hh : (X+sign q (y+1)+(if d.horizontal then 1 else 0))%2=axisParity s := by
    have := axisParity_run s i
    rw [axisParity,hp] at this
    exact this
  cases q <;> simp only [arm,leg,Bool.false_eq_true,ite_false,ite_true,hout] <;>
    cases hd : d <;> cases hc : readColor s i <;>
    simp [hd,Mark,sign,turn,Direction.left,Direction.right,Direction.horizontal,
      move,Prod.ext_iff] at hin hm hh ⊢ <;> omega

theorem elbow (hs : s.pos.1<X) (hc : Clear s X) (hm : Mark s q X y)
    (hl : Once s q X y) (hw : Once s q (X-1) (y+1))
    (hi : 0<i) (hp : (run s i).pos=(X,sign q (y+1)))
    (ha : (run s (arm q i)).pos=(X,sign q y)) :
    readColor s i=false ∧ (run s (leg q i)).pos=(X+1,sign q (y+1)) := by
  have he := (choice hi hp hm).1 ha
  cases hd : readColor s i with
  | false => rw [hd] at he;exact ⟨rfl,he⟩
  | true =>
    rw [hd] at he
    obtain ⟨j,hj,hu,hf⟩ := first (q:=q) (x:=X) (y:=y+1) ⟨i,hp⟩ hs hc
    change readColor s j=false at hf
    have h : i=j := by
      rcases (choice hj hu hm).2 hf with hh|hh
      · have := hl _ _ ha hh
        cases q <;> simp [arm] at this <;> omega
      · have := hw _ _ he hh
        cases q <;> simp [leg] at this <;> omega
    rw [h,hf] at hd
    contradiction

end LangtonsAnt.Basin.Cape
