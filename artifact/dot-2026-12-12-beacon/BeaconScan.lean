import BeaconPhase

/-!
# A phase estimate retaining the last positive chart

Each finite check runs on the current smallest reconstruction.
If it fails, keep the previous phase. Initial phase 16 is the
certified blank phase (12080 modulo 104).
-/
namespace LangtonsAnt.Pigment.Beacon
open Ledger Guide
set_option maxHeartbeats 0
variable {f g : FiniteState} {n i t : Nat}

def probe (f : FiniteState) (n : Nat) :=
  (searchEntry n f).map (fun t => t%104)

def hold (q : Nat → Option Nat) : Nat → Nat
  | 0 => 16
  | n+1 => (q (n+1)).getD (hold q n)

def readout (xs : List Bool) :=
  hold (fun k => probe (model (xs.take k)) k) xs.length

def viewPhase (f : FiniteState) (n : Nat) := readout (tape f.toState n)

theorem hold_eq {q w : Nat → Option Nat} (h : ∀ i≤n, q i=w i) :
    hold q n=hold w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hold,hold,h _ (Nat.le_refl _),ih (fun i l => h i (by omega))]

theorem view_eq (f : FiniteState) (n : Nat) :
    viewPhase f n=hold (fun i => probe (draft f i) i) n := by
  unfold viewPhase readout
  rw [show (tape f.toState n).length=n by simp [tape]]
  apply hold_eq
  intro i l
  simp only [draft,tape,←List.map_take,List.take_range,Nat.min_eq_left l]

theorem next (f : FiniteState) (n : Nat) :
    viewPhase f (n+1)=(probe (draft f (n+1)) (n+1)).getD (viewPhase f n) := by
  rw [view_eq,hold,view_eq]

theorem observed (h : probe f n=some i) : Phase f.toState i := by
  unfold probe at h
  cases e : searchEntry n f with
  | none => simp [e] at h
  | some t =>
    have p := checkEntry_run_sound f t (searchEntry_sound e).2
    rw [e] at h
    exact ⟨t,⟨_,p.standard⟩,Option.some.inj h⟩

theorem same_chart (h : g.toState=f.toState) (t : Nat) :
    checkEntry (g.run t)=checkEntry (f.run t) := by
  rw [Bool.eq_iff_iff,checkEntry_iff,checkEntry_iff]
  have z : (g.run t).toState=(f.run t).toState := by
    rw [FiniteState.toState_run,FiniteState.toState_run,h]
  change EntryAt (g.run t).toState 0 (g.run t).toState.dir (g.run t).toState.pos ↔
    EntryAt (f.run t).toState 0 (f.run t).toState.dir (f.run t).toState.pos
  rw [z]

theorem visible (c : checkEntry (f.run t)=true) (h : g.toState=f.toState)
    (l : t≤n) : ∃ a, probe g n=some a := by
  obtain ⟨j,e⟩ := searchEntry_complete l ((same_chart h t).trans c)
  exact ⟨j%104,by rw [probe,e];rfl⟩

#print axioms next
#print axioms observed
#print axioms visible
end LangtonsAnt.Pigment.Beacon
