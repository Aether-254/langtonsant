import RibbonAllowance

/-!
# Recovering orientation from the 39-step allowance

After the first mark the width has increased to 38. The next mark
on the same axis is therefore on the same side: the intervening
motion cannot reach the opposite exterior. Enlarging only that unused
opposite end now allows the original Link theorem to be reused.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
open Entry

structure Lag (s : State) (a b : Int) (t n : Nat) : Prop where
  positive : 0<n
  wide : 38≤width s a b t
  left : newColumn s a b t=true
  right : newColumn s a b (t+n)=true
  between : ∀ i, 0<i → i<n → newColumn s a b (t+i)=false
  budget : Forward s (t+1) n

variable {s : State} {a b : Int} {t n : Nat} {z : Bool}

theorem Lag.east (h : Lag s a b t n) (hs : Supported s a b)
    (he : eastEnd s b t<(run s (t+1)).pos.1) : Link s (t+1) n := by
  have hr : eastEnd s b (t+n)<(run s (t+n+1)).pos.1 := by
    have hm := (edges_mono s a b (i:=t) (j:=t+n) (by omega)).1
    have hw := h.wide
    unfold width at hw
    have hf := h.budget
    rw [Forward,(advance_east he).2,show t+1+n=t+n+1 by omega] at hf
    change (run s (t+1)).pos.1-39≤(run s (t+n+1)).pos.1 at hf
    have ha := h.right
    rw [newColumn,decide_eq_true_eq] at ha
    omega
  let c := westEnd s a (t+n)-(n:Int)
  have hc (i : Nat) : westEnd s c i≤c := by
    have := edge_initial (fun r => -(run s r).pos.1) (-c) i
    unfold westEnd
    omega
  have hd : westEnd s a (t+n)≤a := by
    have := edge_initial (fun r => -(run s r).pos.1) (-a) (t+n)
    unfold westEnd
    omega
  apply east_link (a:=c) (b:=b) _ _ he
  · refine ⟨h.positive,?_,by rw [newColumn,decide_eq_true_eq];exact .inr he,
      by rw [newColumn,decide_eq_true_eq];exact .inr hr,?_⟩
    · have hw := h.wide
      have hm := (edges_mono s a b (i:=t) (j:=t+n) (by omega)).1
      have hh := hc t
      unfold width at hw ⊢
      unfold c at hh ⊢
      omega
    intro i hi hk
    have hx := h.between i hi hk
    have hm := (edges_mono s a b (i:=t+i) (j:=t+n) (by omega)).1
    have hu : westEnd s c (t+i)≤westEnd s a (t+n) :=
      Int.le_trans (hc (t+i)) (by unfold c;omega)
    rw [newColumn,decide_eq_false_iff_not] at hx ⊢
    omega
  intro p hp
  have := hs p hp
  unfold c
  omega

theorem Lag.linked (h : Lag s a b t n) (hs : Supported s a b) : Link s (t+1) n := by
  have hl := h.left
  rw [newColumn,decide_eq_true_eq] at hl
  rcases hl with hw|he
  · have hx : Lag (rotateState .south s) (-b) (-a) t n := by
      refine ⟨h.positive,?_,by rw [turn_record];exact h.left,by rw [turn_record];exact h.right,
        fun i hi hk => by rw [turn_record];exact h.between i hi hk,h.budget.rotate .south⟩
      obtain ⟨hu,hv⟩ := turn_end s a b t
      have hh := h.wide
      rw [width,hu,hv]
      unfold width at hh
      omega
    apply Link.unrotate (r:=.south)
    apply hx.east hs.opposite
    rw [(turn_end s a b t).1,rotate_run]
    change _< -(run s (t+1)).pos.1
    omega
  exact h.east hs he

theorem Doublet.follow (h : Doublet s a b t z)
    (hw : 37≤width s a b t) (hs : Supported s a b)
    (hb : Forward s (t+1+gap z) (104-gap z)) :
    Link s (t+1+gap z) (104-gap z) := by
  have hg : 10≤gap z ∧ gap z≤14 := by cases z <;> decide
  have hl : newColumn s a b t=true := (h 0 (by decide)).mpr (by omega)
  have hu := width_mono s a b (i:=t+1) (j:=t+gap z) (by omega)
  rw [width_step,hl,ite_eq_left rfl] at hu
  rw [show t+1+gap z=t+gap z+1 by omega] at hb ⊢
  apply Lag.linked _ hs
  refine ⟨by omega,by omega,(h _ (by omega)).mpr (by omega),?_,?_,hb⟩
  · rw [Nat.add_assoc,h _ (by omega)]
    omega
  intro i hi hk
  apply Bool.eq_false_iff.mpr
  rw [Ne,Nat.add_assoc,h _ (by omega)]
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Lag.east
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Lag.linked
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Doublet.follow
