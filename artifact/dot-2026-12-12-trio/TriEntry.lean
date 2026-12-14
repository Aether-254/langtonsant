import TriStages

/-!
# The initial high entrance and exact western re-entries

The unbroken west-of-L history is retained only for the first launch.
Every subsequent launch carries a physical exit ticket, including after
a projection from a wider stage.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Duet (ports)
open WhiteBarrier.RecordCorner

variable {T : Table} {s : State} {X L B : Int} {N t a : Nat} {k : Key}

theorem enter (htab : Closed T) (c : Context s X B N) (ht : t+1 ≤ N)
    (d : Deck T X L B (run s (t+1)).board a k)
    (h : Ticket T s L B t a k) (hw : (run s t).pos.1<L)
    (hx : (run s (t+1)).pos.1=L) (hd : (run s (t+1)).dir=.east) :
    Cleared T (run s (t+1)) B a k := by
  let y := weight (run s (t+1)).pos-B
  have heq : weight (run s (t+1)).pos = weight (run s t).pos+1 := by
    have e : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
    rw [e,hd]
    simp [move,weight];omega
  have hh : y ∈ ports := by
    have hp := even_port c ht (by rw [hd];rfl)
    have := c.band t (by omega)
    exact (List.mem_cons.mp hp).resolve_left (by omega)
  have hleft := h.next hw
  have bounds := d.bounds
  have perm : (entrants ⟨T,k⟩ y.toNat).testBit a = true := by
    rcases hleft with ⟨rfl,rfl,hprev⟩ | ⟨i,hi,hp,hd',hprev,hc⟩
    · have h6 := LocalFront.first_east_six s L B c.axis (by have := c.west;omega)
        (fun p h => c.white p (by unfold Nested.zone at h; omega))
        (t+1) ⟨hx,hprev⟩ (fun j hj _ => (c.band j (by omega)).1)
      exact first_ok T (by unfold y;omega)
    have band (j : Nat) (hj : j≤t+1) :
        B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+↑(14:Nat) :=
      c.band j (by omega)
    have hi' : i<t+1 := by
      by_cases he : i=t+1
      · rw [he] at hp;omega
      omega
    have launch := Twelve.Western.canLaunch_sound (W:=14) (e:=y.toNat) (by decide)
      (by have := c.west;omega : s.pos.1<L-4)
      (fun p hp => c.white p (by omega)) c.axis band hi' hp hd' hprev hx hd
      (by have := c.band (t+1) ht; unfold y;omega)
      (d.left.join d.suffix d.ha)
    exact entry_ok d.ha d.hb d.hc launch.2.2 hc
  have chk := htab.2 k d.active
  simp only [check,Bool.and_eq_true] at chk
  have ok := List.all_eq_true.mp chk.2.1 y hh
  rw [Cleared,hd]
  exact ⟨_,perm,line_ok ok perm⟩

theorem exterior (htab : Closed T) (c : Context s X B N) (ht : t ≤ N)
    (d : Deck T X L B (run s t).board a k)
    (hw : (run s t).pos.1<L) (h : Ticket T s L B t a k) :
    Progress T s X B N t := by
  by_cases he : t=N
  · subst t; exact .inl (d.end_right htab)
  have dn : Deck T X L B (run s (t+1)).board a k := d.outside hw
  refine .inr ⟨t+1,L,a,k,by omega,by omega,dn,?_⟩
  by_cases hu : (run s (t+1)).pos.1<L
  · exact .outside hu (h.next hw)
  have e : (run s (t+1)).pos = move (run s t).pos (run s (t+1)).dir := rfl
  have hm : (run s (t+1)).pos.1=L ∧ (run s (t+1)).dir=.east := by
    rw [e] at hu ⊢
    generalize (run s (t+1)).dir = q at hu ⊢
    cases q <;> simp [move] at hu ⊢ <;> omega
  exact .inside hm.1 (by rw [hm.2];rfl) (enter htab c (by omega) dn h hw hm.1 hm.2)

#print axioms enter
#print axioms exterior
end LangtonsAnt.ExposedColumn.Trio
