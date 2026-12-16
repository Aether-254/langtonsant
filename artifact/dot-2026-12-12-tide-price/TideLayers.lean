import TideLimit

/-!
# Positive-order threshold in the ambient binary shift

Index i here always means **i+1** derivatives. Positive order
matters: the starting family is not known to be closed.
-/
namespace LangtonsAnt.Pigment.Tide
open Strata
set_option maxHeartbeats 790000
variable {x : Stream} {d i j c b : Nat}

def Level (x : Stream) (i c : Nat) := peel (i+1) (Good (Cap c)) x
noncomputable def need (x : Stream) (i : Nat) := least (Level x i)

theorem relax (a : Level x i b) (l : b≤c) : Level x i c :=
  Buoy.mono_peel (A:=Good (Cap b)) (B:=Good (Cap c))
    (fun _ u => ⟨increase l u.1,u.2⟩) _ _ a

theorem pay (a : Level x i c) : Level x (i+1) (c+1) := by
  rw [Level,Buoy.advance]
  apply Buoy.mono_peel (A:=Good (Cap c)) _ _ x a
  intro y h
  have t : Good (derive (Good (Cap (c+1)))) y := by rw [Buoy.step_cap];exact h
  exact t.1

theorem earlier (a : Level x (i+1) c) : Level x i c := by
  change derive (derive (peel i (Good (Cap c)))) x at a
  have t := Buoy.mono_derive (A:=derive (peel i (Good (Cap c))))
    (B:=closure (peel i (Good (Cap c)))) (fun _ u => adherent u) _ a
  rw [derive_closure] at t
  exact t

theorem cost (h : Minimal d x) (a : Level x i c) : d+i+1≤c :=
  Buoy.upper (k:=i+1) (C:=c) h (Buoy.mono_peel
    (A:=Good (Cap c)) (B:=Cap c) (fun _ u => u.1) _ _ a)

theorem first (h : Minimal d x) : Level x 0 c ↔ crest x≤c ∧ d+1≤c := by
  constructor
  · intro a
    exact ⟨(limit h).mp (adherent a),cost h a⟩
  rintro ⟨u,l⟩
  by_cases s : Standard x
  · exact (Buoy.ambient_iff (k:=1) (C:=c) ⟨h,s⟩).mpr l
  intro n
  obtain ⟨y,m,q⟩ := (limit h).mpr u n
  exact ⟨y,m,q,fun e => s (e ▸ m.2)⟩

theorem finite (h : Minimal d x) (i : Nat) :
    Level x i (max (crest x) (d+1)+i) := by
  induction i with
  | zero => exact (first h).mpr ⟨Nat.le_max_left ..,Nat.le_max_right ..⟩
  | succ _ ih => exact pay ih

theorem threshold (h : Minimal d x) : Level x i c ↔ need x i≤c :=
  cutoff (P:=Level x i) ⟨_,finite h i⟩ relax

theorem member (h : Minimal d x) (i : Nat) : Level x i (need x i) :=
  (threshold h).mpr (Nat.le_refl _)

theorem initial (h : Minimal d x) : need x 0=max (crest x) (d+1) := by
  have u := (first h).mp (member h 0)
  exact Nat.le_antisymm ((threshold h).mp (finite h 0)) (Nat.max_le.mpr u)

theorem neighbor (h : Minimal d x) (i : Nat) :
    need x i≤need x (i+1) ∧ need x (i+1)≤need x i+1 :=
  ⟨(threshold h).mp (earlier (member h (i+1))),(threshold h).mp (pay (member h i))⟩

theorem envelope (h : Minimal d x) (i : Nat) :
    d+i+1≤need x i ∧ need x i≤max (crest x) (d+1)+i :=
  ⟨cost h (member h i),(threshold h).mp (finite h i)⟩

#print axioms pay
#print axioms earlier
#print axioms cost
#print axioms first
#print axioms finite
#print axioms threshold
#print axioms initial
#print axioms neighbor
#print axioms envelope
end LangtonsAnt.Pigment.Tide
