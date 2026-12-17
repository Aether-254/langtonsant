import TraceLock

/-!
# Two target periods expose all visible relative parities
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit

open Fit

variable {s : State} {p z : Box} {w : Nat → Bool} {T U P q n i : Nat}

theorem Reads.advance {k : Nat} (h : Reads s p T w (q*k+n))
    (hw : Cycle w q) : Reads s p (T+q*k) w n := by
  intro j hj
  rw [Nat.add_assoc,h _ (by omega),hw.lift]

theorem Locked.pass (h : Locked s z U P) (hp : Covers p z) (ht : U≤T)
    (hw : Cycle w q) (hq : 0<q) (hr : Reads s p T w (2*q+n)) (hi : i<n) :
    w i=true ↔ bit s z (T+2*q+i)=true ∧ Visible w i := by
  have ei : bit s p (T+2*q+i)=w i := by
    rw [Nat.add_assoc,hr _ (by omega),Nat.mul_comm 2 q,hw.lift]
  constructor
  · intro he
    exact ⟨((keep s hp _).mp (ei.trans he)).1,i,he,rfl⟩
  rintro ⟨hi',hv⟩
  obtain ⟨j,hj,hwj,he⟩ := hv.early hw hq
  obtain ⟨hb,hl⟩ := (keep s hp (T+j)).mp ((hr j (by omega)).trans hwj)
  have hd : (side s (T+j)).horizontal=(side s (T+2*q+i)).horizontal := by
    rw [Nat.add_assoc T,axis]
    omega
  have hs := h.same _ (by omega) _ (by omega) hb hi' hd
  have hg := (ordered hb hi' hs).mpr (by omega)
  rw [hs] at hl
  exact ei.symm.trans ((keep s hp _).mpr ⟨hi',Int.lt_trans hl hg⟩)

theorem Cycle.reduce (hw : Cycle w q) (i : Nat) : w (i%q)=w i := by
  rw [←hw.mul _ (i/q),Nat.mod_add_div]

theorem Visible.reduce (h : Visible w i) (hw : Cycle w q) : Visible w (i%q) := by
  obtain ⟨j,hj,he⟩ := h
  by_cases hq : q%2=0
  · exact ⟨j,hj,by rw [Nat.mod_mod_of_dvd i (Nat.dvd_of_mod_eq_zero hq),he]⟩
  exact hw.odd hq ⟨j,hj⟩ _

end LangtonsAnt.FinitePassage.Span.History.TraceLimit

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reads.advance
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Locked.pass
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cycle.reduce
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Visible.reduce
