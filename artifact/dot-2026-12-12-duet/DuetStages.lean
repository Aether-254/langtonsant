import DuetCheck

/-!
# Exterior motion and entry into the two-column verifier

X names the penultimate column. A checkpoint west of X retains the
time of the latest west exit so the actual trajectory, not a reachability
assumption on an arbitrary transfer graph, supplies the next legal launch.
-/
namespace LangtonsAnt.ExposedColumn.Duet
open Twelve.Energy (arrival)
open WidthTen (dy dx pairStep)

structure Context (s : State) (X B : Int) (N : Nat) : Prop where
  west : s.pos.1 < X-4
  white : ∀ p : Point, X-4 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  band : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14
  edge : ∀ i, i ≤ N → (run s i).pos.1 ≤ X+1
  finalWest : (run s N).pos.1 ≤ X

structure Deck (T : Table) (X B : Int) (q : Board) (a b : Nat) : Prop where
  ha : a < 32768
  hb : b < 32768
  live : T.live.testBit b = true
  left : ColMask X B q a
  right : Tape (X+1) B q b

def Ticket (T : Table) (s : State) (X B : Int) (t a b : Nat) : Prop :=
  (a=0 ∧ b=0) ∨ ∃ i, i ≤ t ∧ (run s i).pos.1=X-1 ∧ (run s i).dir=.west ∧
    (∀ j, i≤j → j<t → (run s j).pos.1<X) ∧
    (T.row b (tag (arrival (weight (run s i).pos-B)))).testBit a = true

def Cleared (T : Table) (s : State) (B : Int) (a b : Nat) : Prop :=
  ∃ S : Nat, S.testBit a = true ∧ transfer S ⟨T,b⟩ (weight s.pos-B) s.dir = true

inductive Stage (T : Table) (s : State) (X B : Int) (t a b : Nat) : Prop where
  | outside (hw : (run s t).pos.1<X) (ticket : Ticket T s X B t a b)
  | inside (hx : (run s t).pos.1=X) (hd : (run s t).dir.horizontal = true)
      (entry : Cleared T (run s t) B a b)

def Right (T : Table) (X B : Int) (s : State) : Prop :=
  ∃ b, b<32768 ∧ T.live.testBit b = true ∧ Tape (X+1) B s.board b

def Progress (T : Table) (s : State) (X B : Int) (N t : Nat) : Prop :=
  Right T X B (run s N) ∨ ∃ u a b, t<u ∧ u≤N ∧
    Deck T X B (run s u).board a b ∧ Stage T s X B u a b

variable {T : Table} {s : State} {X B : Int} {N t a b : Nat}

theorem Deck.end_right {q : State} (d : Deck T X B q.board a b) :
    Right T X B q := ⟨b,d.hb,d.live,d.right⟩

theorem Deck.outside (d : Deck T X B s.board a b) (hw : s.pos.1<X) :
    Deck T X B (step s).board a b := by
  refine ⟨d.ha,d.hb,d.live,?_,d.right.west (by omega)⟩
  intro p hp hl hu
  have hn : p ≠ s.pos := by intro h;subst p;omega
  exact (flip_other _ hn).trans (d.left p hp hl hu)

theorem Ticket.next (h : Ticket T s X B t a b) (hw : (run s t).pos.1<X) :
    Ticket T s X B (t+1) a b := by
  rcases h with h|⟨i,hi,hx,hd,hprev,hc⟩
  · exact .inl h
  refine .inr ⟨i,by omega,hx,hd,?_,hc⟩
  intro j hj hj'
  by_cases he : j=t
  · exact he ▸ hw
  exact hprev j hj (by omega)

private theorem ports_of_height {y : Int} (hh : 1≤y) (hmax : y≤14) (hp : y%2=0) :
    y ∈ ports := by simp only [ports,List.mem_cons,List.not_mem_nil,or_false];omega

theorem enter (htab : Closed T) (c : Context s X B N) (ht : t+1 ≤ N)
    (d : Deck T X B (run s (t+1)).board a b)
    (h : Ticket T s X B t a b) (hw : (run s t).pos.1<X)
    (hx : (run s (t+1)).pos.1=X) (hd : (run s (t+1)).dir=.east) :
    Cleared T (run s (t+1)) B a b := by
  let y := weight (run s (t+1)).pos-B
  have heq : weight (run s (t+1)).pos = weight (run s t).pos+1 := by
    have e : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [e,hd]
    simp [move,weight];omega
  have hh : 1 ≤ y ∧ y ≤ 14 ∧ y%2=0 := by
    have p := c.axis.trans (axisParity_run s (t+1)).symm
    simp only [axisParity,hd,Direction.horizontal,ite_true] at p
    have := c.band t (by omega)
    have := c.band (t+1) ht
    unfold y;omega
  have perm : (entrants ⟨T,b⟩ y.toNat).testBit a = true := by
    rcases h with ⟨rfl,rfl⟩ | ⟨i,hi,hp,hd',hprev,hc⟩
    · exact first_ok _ _
    have band (j : Nat) (hj : j≤t+1) :
        B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+↑(14:Nat) :=
      c.band j (by omega)
    have walk (j : Nat) (hij : i≤j) (hj : j<t+1) : (run s j).pos.1<X := by
      by_cases h' : j=t
      · exact h' ▸ hw
      exact hprev j hij (by omega)
    have launch := Twelve.Western.canLaunch_sound (W:=14) (e:=y.toNat) (by decide)
      c.west c.white c.axis band (by omega : i<t+1) hp hd' walk hx hd
      (by unfold y at *; omega) (d.left.join d.right d.ha)
    exact entry_ok d.ha d.hb launch.2.2 hc
  have chk := htab.2 b d.live
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp chk).1 y
    (ports_of_height hh.1 hh.2.1 hh.2.2)
  rw [Cleared,hd]
  exact ⟨_,perm,line_ok ok perm⟩

theorem exterior (htab : Closed T) (c : Context s X B N) (ht : t ≤ N)
    (d : Deck T X B (run s t).board a b)
    (hw : (run s t).pos.1<X) (h : Ticket T s X B t a b) :
    Progress T s X B N t := by
  by_cases he : t=N
  · subst t; exact .inl d.end_right
  have dn : Deck T X B (run s (t+1)).board a b := d.outside hw
  refine .inr ⟨t+1,a,b,by omega,by omega,dn,?_⟩
  by_cases hu : (run s (t+1)).pos.1<X
  · exact .outside hu (h.next hw)
  have e : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  have hm : (run s (t+1)).pos.1=X ∧ (run s (t+1)).dir=.east := by
    rw [e] at hu ⊢
    generalize (run s (t+1)).dir = q at hu ⊢
    cases q <;> simp [move] at hu ⊢ <;> omega
  exact .inside hm.1 (by rw [hm.2];rfl) (enter htab c (by omega) dn h hw hm.1 hm.2)

#print axioms exterior
end LangtonsAnt.ExposedColumn.Duet

