import PassageEnclosed

/-!
# Periodic binary record signals characterize physical translation

The converse has one delicate case: an eventually zero signal would
be periodic. It is impossible by escape from every finite rectangle,
without needing an ink premise for that step.
-/
namespace LangtonsAnt.FinitePassage.Span

private def cells (a b c d : Int) : List Point :=
  (List.range ((b-a).toNat+1)).flatMap fun i : Nat =>
    (List.range ((d-c).toNat+1)).map fun j : Nat => (a+i,c+j)

private theorem mem_cells {a b c d : Int} {p : Point}
    (h : (a≤p.1 ∧ p.1≤b) ∧ (c≤p.2 ∧ p.2≤d)) : p∈cells a b c d := by
  apply List.mem_flatMap.mpr
  refine ⟨(p.1-a).toNat,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨(p.2-c).toNat,List.mem_range.mpr (by omega),Prod.ext (by dsimp;omega) (by dsimp;omega)⟩

theorem later_record (s : State) (a b c d : Int) (T : Nat) :
    ∃ t≥T, record s a b c d t=true := by
  obtain ⟨n,hn,hout⟩ := escapes_finite_set_after s
    (cells (westEnd s a T) (eastEnd s b T)
      (westEnd (rotateState .east s) c T) (eastEnd (rotateState .east s) d T)) T
  apply Classical.byContradiction
  intro he
  have hz : events s a b c d T (n-T)=[] :=
    empty_iff.mpr (fun j _ => Bool.eq_false_iff.mpr (fun hj => he ⟨T+j,by omega,hj⟩))
  have hp := quiet_iff_enclosed.mp hz (n-T) (Nat.le_refl _)
  rw [Nat.add_sub_of_le hn] at hp
  exact hout (mem_cells hp)

/-- A period q of the signal from time U. No minimality is assumed. -/
def SignalCycle (s : State) (a b c d : Int) (U q : Nat) : Prop :=
  ∀ t≥U, record s a b c d (t+q)=record s a b c d t

def Repeats (s : State) (a b c d : Int) : Prop :=
  ∃ U q : Nat, 0<q ∧ SignalCycle s a b c d U q

variable {s : State} {a b c d : Int} {U q T : Nat}

theorem SignalCycle.iterate (h : SignalCycle s a b c d U q) (ht : U≤T) (k : Nat) :
    record s a b c d (T+q*k)=record s a b c d T := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,h _ (by omega),ih]

theorem SignalCycle.events_shift (h : SignalCycle s a b c d U q) (ht : U≤T) (k N : Nat) :
    events s a b c d (T+q*k) N=events s a b c d T N := by
  unfold events
  apply List.filter_congr
  intro i _
  rw [Nat.add_right_comm]
  exact h.iterate (by omega) k

theorem SignalCycle.positive (h : SignalCycle s a b c d U q) (hq : 0<q) (ht : U≤T) :
    0<(events s a b c d T q).length := by
  obtain ⟨n,hn,he⟩ := later_record s a b c d T
  have hd := Nat.div_add_mod (n-T) q
  apply List.length_pos_of_mem (a := (n-T)%q)
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
  rw [←h.iterate (T:=T+(n-T)%q) (by omega) ((n-T)/q),
    show T+(n-T)%q+q*((n-T)/q)=n by omega]
  exact he

theorem SignalCycle.count (h : SignalCycle s a b c d U q) (ht : U≤T) (k : Nat) :
    (events s a b c d T (q*k)).length=k*(events s a b c d T q).length := by
  induction k with
  | zero => simp [events]
  | succ k ih =>
    have he := event_change s a b c d T (q*(k+1))
    rw [Nat.mul_succ,←Nat.add_assoc,event_change,event_change,h.events_shift ht k q,ih] at he
    rw [Nat.succ_mul,Nat.mul_succ]
    omega

theorem SignalCycle.bound (h : SignalCycle s a b c d U q) (hl : InkRectangle s a b c d)
    (ht : U≤T) : 21*(events s a b c d T q).length≤q := by
  have he := twenty_one_events hl T (q*616)
  rw [h.count ht] at he
  omega

theorem SignalCycle.lower (h : SignalCycle s a b c d U q) (hl : InkRectangle s a b c d)
    (hq : 0<q) : 21≤q := by
  have h0 := h.positive hq (Nat.le_refl U)
  have h1 := h.bound hl (Nat.le_refl U)
  omega

/-- The period may belong only to the record signal, not to the pose. -/
theorem repeats_iff (h : InkRectangle s a b c d) :
    Repeats s a b c d ↔ PeriodicTail s := by
  constructor
  · rintro ⟨u,p,hp,hc⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨L,hL⟩ := sparse h hn p
    have he := hL u (p*L) (Nat.le_mul_of_pos_left _ hp)
    rw [hc.count (Nat.le_refl _)] at he
    have h1 := hc.positive hp (Nat.le_refl u)
    exact Nat.not_le.mpr he (Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right _ h1))
  · rintro ⟨t,p,v,hp,hh⟩
    obtain ⟨u,_,hu,_⟩ := event_schedule hh a b c d
    exact ⟨u,p,hp,hu⟩

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.later_record
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.positive
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.count
#print axioms LangtonsAnt.FinitePassage.Span.SignalCycle.lower
#print axioms LangtonsAnt.FinitePassage.Span.repeats_iff
