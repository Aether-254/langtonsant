import TwelveLocalGate
import TwelveReplay

/-!
# Bounded right-hand excursions

The executable guard checks that a nonterminal pair never starts on
or beyond a requested eastern threshold. The crude x+k bound follows
without any additional simulation. Tighter bounds can be certified
independently, without changing the accepted roster.
-/

namespace LangtonsAnt.Twelve
open WidthTen (Outcome)

/-- Every nonterminal pair in this replay starts strictly west of cap.
A west return, a strip exit or a seed is already sufficient for control. -/
def clearBefore (cap : Nat) : Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, _ => true
  | k+1, b, x, H, east =>
    if !inBand H || x == 0 || isSeed b x H east then true
    else if cap ≤ x then false
    else
      let base := 13*(x-1)
      let i := base+(H-1)
      let up := b.testBit i == east
      let M := shift H up
      if !inBand M then true
      else
        let j := base+(M-1)
        let right := b.testBit j != up
        clearBefore cap k (b ^^^ 2^i ^^^ 2^j) (shift x right) (shift M right) right

theorem clearBefore_fuel {cap k b x H : Nat} {east : Bool} (h : x+k ≤ cap) :
    clearBefore cap k b x H east = true := by
  induction k generalizing b x H east with
  | zero => rfl
  | succ k ih =>
    rw [clearBefore]
    split
    · rfl
    rw [ite_eq_right (by omega)]
    dsimp only
    split
    · rfl
    apply ih
    have hs (v : Bool) : shift x v + k ≤ cap := by cases v <;> simp [shift] <;> omega
    exact hs _

theorem same_x_after_turn {s : State} (h : s.dir.horizontal=true) :
    (step s).pos.1 = s.pos.1 := by
  change (move s.pos (turn (s.board s.pos) s.dir)).1 = _
  cases hd : s.dir <;> rw [hd] at h <;> cases hb : s.board s.pos <;> first | rfl | contradiction

theorem room_for_pair {s : State} {t N : Nat} (ht : t ≤ N)
    (hd : (run s t).dir.horizontal = true)
    (hx : (run s t).pos.1 < (run s N).pos.1) : t+2 ≤ N := by
  have he : (run s (t+1)).pos.1 = (run s t).pos.1 := same_x_after_turn hd
  have ht' : t ≠ N := by intro h;subst t;omega
  have ht'' : t+1 ≠ N := by intro h;subst N;omega
  omega

def Timed (s : State) (X B : Int) (a t N : Nat) : Outcome → Prop
  | .timeout => True
  | .wall => False
  | .seed => ∃ j, t ≤ j ∧ j ≤ N ∧ Subband.Embedded 13 B (run s j)
  | .west z y => ∃ j, t ≤ j ∧ j ≤ N ∧ (run s j).pos.1=X ∧ (run s j).dir=.west ∧
      weight (run s j).pos-B=y ∧ ColMask X B (run s j).board a ∧ Tape (X+1) B (run s j).board z

private theorem Timed.earlier {s : State} {X B : Int} {a i j N : Nat} {o : Outcome}
    (h : Timed s X B a j N o) (hle : i ≤ j) : Timed s X B a i N o := by
  cases o with
  | timeout => trivial
  | wall => exact h
  | seed =>
    obtain ⟨k,hk,hs⟩ := h
    exact ⟨k,by omega,hs⟩
  | west z y =>
    obtain ⟨k,hk,hs⟩ := h
    exact ⟨k,by omega,hs⟩

private theorem timed_paired {s : State} {X B : Int} {a b x H t N k cap : Nat} {east : Bool}
    (hs : Guard s X B N) (ht : t ≤ N) (hn : X+cap ≤ (run s N).pos.1)
    (h : Tracks X B a b x H east (run s t))
    (hc : clearBefore cap k b x H east = true) :
    Timed s X B a t N (paired k b x H east) := by
  induction k generalizing t b x H east with
  | zero => trivial
  | succ k ih =>
    have hwt := h.ypos
    have hpos := h.xpos
    have hh := hs t ht (by omega)
    have hin : inBand H = true := by simp [inBand];omega
    rw [paired,hin]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,beq_iff_eq]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      exact ⟨t,by omega,ht,by omega,by rw [h.dir,h.west hx];rfl,by omega,h.col,h.tape⟩
    rw [ite_eq_right hx]
    by_cases hg : isSeed b x H east = true
    · rw [ite_eq_left hg]
      exact ⟨t,Nat.le_refl _,ht,h.seed (by omega) hg⟩
    rw [ite_eq_right hg]
    rw [clearBefore,hin] at hc
    simp only [Bool.or_eq_true,Bool.not_true,Bool.false_eq_true,beq_iff_eq,hx,hg,
      or_self,↓reduceIte] at hc
    by_cases hcap : cap ≤ x
    · simp [hcap] at hc
    rw [ite_eq_right hcap] at hc
    have hd : (run s t).dir.horizontal = true := by rw [h.dir];cases east <;> rfl
    have hnexttime := room_for_pair ht hd (by omega)
    have hx' : (run s (t+1)).pos.1 = (run s t).pos.1 := same_x_after_turn hd
    obtain ⟨hin',hnext⟩ := h.advance (by omega) hh (hs (t+1) (by omega) (by omega))
    simp only [hin',Bool.not_true,Bool.false_eq_true,↓reduceIte] at hc ⊢
    exact (ih hnexttime hnext hc).earlier (by omega)

theorem timed_replay {s : State} {X B : Int} {a b t N k cap : Nat}
    (hs : Guard s X B N) (ht : t ≤ N) (hn : X+cap ≤ (run s N).pos.1)
    (hx : (run s t).pos.1=X+1) (hd : (run s t).dir=.east)
    (ha : ColMask X B (run s t).board a) (hz : Tape (X+1) B (run s t).board b)
    (hc : clearBefore cap k b 1 ((weight (run s t).pos-B).toNat+1) true = true) :
    Timed s X B a t N (replay k b (weight (run s t).pos-B)) := by
  have hp := hs t ht (by omega)
  exact timed_paired hs ht hn ⟨ha,hz,by omega,by omega,hd,by decide⟩ hc

#print axioms timed_replay
#print axioms clearBefore_fuel

end LangtonsAnt.Twelve

