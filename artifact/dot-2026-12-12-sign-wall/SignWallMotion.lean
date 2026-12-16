import SignTraceTransfer
import ReadTail

/-!
# Periodic driving with a finite exceptional set

The reference must be constant outside X. A query interval
avoiding X has precisely the reads of an aligned late interval.
The late motion is already known to translate qualitatively.
-/

namespace LangtonsAnt.SignTrace.Wall

def Driven (s : State) (X : List Point) (T P : Nat) :=
  0<P ∧ ∃ R c, Apart R plain X c ∧ Repeats (signal R s) T P

def Clear (s : State) (X : List Point) (a n : Nat) :=
  ∀ i, i<n → (run s (a+i)).pos∉X

variable {s : State} {X : List Point} {T P a b n : Nat}

theorem late (h : Driven s X T P) :
    ∃ U v, T≤U ∧ HighwayFrom s U P v ∧ (∀ i, U≤i → (run s i).pos∉X) := by
  obtain ⟨hp,R,c,hoff,hs⟩ := h
  obtain ⟨U,hu,hx⟩ := tail hs hp X
  have hr : Repeats (readColor s) U P := by
    rw [←reads]
    intro i hi
    rw [←outside hoff (hx _ (by omega : U≤i+P)),←outside hoff (hx _ hi),hs _ (by omega)]
  obtain ⟨v,hv⟩ := highwayFrom_iff_reads.mpr hr
  exact ⟨U,v,hu,hv,hx⟩

theorem match_late (h : Driven s X T P) (ha : T≤a) (hx : Clear s X a n) :
    ∃ b v, HighwayFrom s b P v ∧
      ∀ i, i<n → readColor s (a+i)=readColor s (b+i) := by
  obtain ⟨U,v,hu,hw,he⟩ := late h
  obtain ⟨hp,R,c,hoff,hs⟩ := h
  have hb : U≤a+U*P := by
    have := Nat.mul_le_mul_left U hp
    omega
  refine ⟨a+U*P,v,fun i hi => hw i (by omega),?_⟩
  intro i hi
  have hm : signal R s (a+U*P+i)=signal R s (a+i) := by
    rw [show a+U*P+i=a+i+U*P by omega]
    exact multiples hs (by omega) U
  rw [←reads,←outside hoff (hx _ hi),←outside hoff (he _ (by omega : U≤a+U*P+i)),hm]

theorem rigid (he : ∀ i, i<n → readColor s (a+i)=readColor s (b+i)) :
    ∃ r u, ∀ i, i≤n →
      (run s (a+i)).pos=addPoint u (rotatePoint r (run s (b+i)).pos) ∧
      (run s (a+i)).dir=rotateDir r (run s (b+i)).dir := by
  obtain ⟨r,hr⟩ := ReadTail.align (run s b).dir (run s a).dir
  let u := subPoint (run s a).pos (rotatePoint r (run s b).pos)
  refine ⟨r,u,?_⟩
  intro i hi
  induction i with
  | zero =>
    refine ⟨?_,hr⟩
    unfold u
    apply Prod.ext <;> simp only [addPoint,subPoint,Nat.add_zero] <;> omega
  | succ i ih =>
    obtain ⟨hp,hd⟩ := ih (by omega)
    have hn : (run s (a+i+1)).dir=rotateDir r (run s (b+i+1)).dir := by
      change turn (readColor s (a+i)) (run s (a+i)).dir=
        rotateDir r (turn (readColor s (b+i)) (run s (b+i)).dir)
      rw [he _ (by omega),hd,rotateDir_turn]
    rw [←Nat.add_assoc,←Nat.add_assoc]
    refine ⟨?_,hn⟩
    change move (run s (a+i)).pos (run s (a+i+1)).dir=
      addPoint u (rotatePoint r (move (run s (b+i)).pos (run s (b+i+1)).dir))
    rw [hp,hn,move_addPoint,rotatePoint_move]

end LangtonsAnt.SignTrace.Wall
