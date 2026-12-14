import FoldExtreme

/-!
# The physical 98-step excursion inside every 102-step sample gap

No simulation of this excursion is needed. Take a remote recurring
early list, whose longest preterminal duration is 98. Equality in
the gap bound rigidly determines its departure and return clocks.
Pulling that flight back by the certified shift identifies the
excursion even in the very first such gap after the given snapshot.
-/

namespace LangtonsAnt.FreshPieces.Fold.Sample
open DiagonalStrip

variable {s : State} {X Y : Int} {t : Nat}

theorem late_flight (h : Snapshot s X Y late t) :
    Flight s (X+1) (t+1) (t+100) := by
  obtain ⟨hv,hw⟩ := late_schedule h t
  obtain ⟨a,r,hf,_,hr⟩ := (early_return hw.snapshot).2
  have hi : t≤a := by
    have hx := x_le_xstart_add_time s (a+1)
    have hy : X+t*2+1≤(run s (a+1)).pos.1 := hf.enter.2
    have := h.before
    omega
  have hg : Gaps s X 102 := (h.horizon_iff second.1).mp (Nat.le_of_eq sharp.2)
  have h₀ := (h.trigger second.1).1.final
  have he : X+(t:Int)*2+1=X+((t*2+1:Nat):Int) := by omega
  rw [he] at hf
  obtain ⟨v,w,hv',hw',ha,hb,_⟩ := hg.extreme h₀ hf hi (by omega)
  rw [←he] at hf hv' hw'
  rw [Int.add_sub_cancel] at hv'
  have := hv'.unique hv.final
  have := hw'.unique hw.final
  apply Flight.pullback (k:=t) (h.trigger second.1).2 (by omega)
  change Flight s (X+1+(t:Int)*2) (t+1+104*t) (t+100+104*t)
  rwa [show X+1+(t:Int)*2=X+(t:Int)*2+1 by omega,
    show t+1+104*t=a by omega,show t+100+104*t=r by omega]

theorem chamber (h : Snapshot s X Y late t) (k : Nat) :
    let u := t+104*k
    let Z := X+k*2
    Final s Z u ∧ Flight s (Z+1) (u+1) (u+100) ∧
      Final s (Z+1) (u+102) ∧ Final s (Z+2) (u+104) := by
  obtain ⟨hv,hw⟩ := late_schedule h k
  have hg := (late_schedule h (k+1)).1.final
  rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,
    Nat.mul_succ,←Nat.add_assoc] at hg
  exact ⟨hv.final,late_flight hv.snapshot,hw.final,hg⟩

theorem sharp_gap :
    ∃ (s : State) (X : Int) (t : Nat), FiniteSupport s.board ∧
      Final s X t ∧ Gaps s X 102 ∧ Flight s (X+1) (t+1) (t+100) ∧
      Final s (X+1) (t+102) := by
  have h := (test_complete second.1 (k:=52) (by decide)).snapshot
  have hg := (h.horizon_iff second.1).mp (Nat.le_of_eq sharp.2)
  have he := (late_schedule h 0).2.final
  simp only [Int.natCast_zero,Int.zero_mul,Nat.mul_zero,Int.add_zero,Nat.add_zero] at he
  exact ⟨_,_,_,seed_finite _ _,(h.trigger second.1).1.final,hg,late_flight h,he⟩

#print axioms late_flight
#print axioms chamber
#print axioms sharp_gap

end LangtonsAnt.FreshPieces.Fold.Sample
