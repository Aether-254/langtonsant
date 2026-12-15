import EchoCore

/-!
# Exactly filling an initial count without changing a clock

The signed projection in the drift direction is bounded below on
an eventually translating trajectory. Place surplus marks even
farther back than this bound and all previous marks.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {T P C n : Nat} {s : State} {v : Point} {f : FiniteState}

theorem floor (h : HighwayFrom s T P v) (p : 0<P) (n : Nat) :
    rise s v 0-T-P≤rise s v n := by
  by_cases a : n<T
  · have m := rise_gap s v (Nat.zero_le n)
    omega
  let r := (n-T)%P
  let q := (n-T)/P
  have e : T+(r+q*P)=n := by
    unfold r q
    rw [Nat.mul_comm _ P,Nat.mod_add_div];omega
  have l : r<P := Nat.mod_lt _ p
  have x := rise_gap s v (Nat.zero_le (T+r))
  have u := rise_mul (advance h) r q
  simp only [rise,←run_add,e] at u
  unfold rise at x ⊢
  omega

theorem below (v : Point) (m : Int) (xs : List Point) :
    ∃ p∉xs, gauge v p<m := by
  induction xs generalizing m with
  | nil =>
    refine ⟨(axis v.1 (m-1),0),by simp,?_⟩
    simp only [gauge,axis]
    split <;> split <;> omega
  | cons p xs ih =>
    obtain ⟨q,d,u⟩ := ih (min m (gauge v p))
    have e : q≠p := by intro z;rw [z] at u;omega
    exact ⟨q,by simp [d,e],by omega⟩

theorem extend (d : f.black.Nodup) (p : 0<P) (c : Clock T P f.toState) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=f.black.length+1 ∧
      g.pos=f.pos ∧ g.dir=f.dir ∧ EqualReads g.toState f.toState := by
  obtain ⟨v,h⟩ := c
  obtain ⟨x,u,l⟩ := below v (rise f.toState v 0-T-P) f.black
  let g : FiniteState := ⟨x::f.black,f.pos,f.dir⟩
  refine ⟨g,List.nodup_cons.mpr ⟨u,d⟩,rfl,rfl,rfl,?_⟩
  intro k
  suffices w : Same g.toState f.toState (k+1) from w k (by omega)
  apply (cylinder (s:=g.toState) (t:=f.toState) rfl rfl).mpr
  intro j _
  have a : (run f.toState j).pos≠x := by
    intro e
    have q := floor h p j
    unfold rise at q
    rw [e] at q
    unfold rise at l
    omega
  change decide (_∈x::f.black)=decide (_∈f.black)
  simp [a]

theorem fill (d : f.black.Nodup) (p : 0<P) (c : Clock T P f.toState) (u : f.black.length≤C) :
    ∃ g : FiniteState, g.black.Nodup ∧ g.black.length=C ∧
      g.pos=f.pos ∧ g.dir=f.dir ∧ EqualReads g.toState f.toState := by
  obtain ⟨k,rfl⟩ := Nat.le.dest u
  clear u
  induction k with
  | zero => exact ⟨f,d,rfl,rfl,rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨g,b,l,x,r,e⟩ := ih
    obtain ⟨z,a,m,y,j,w⟩ := extend b p (Clock.invariant T P e.symm c)
    exact ⟨z,a,by omega,y.trans x,j.trans r,fun i => (w i).trans (e i)⟩

#print axioms floor
#print axioms extend
#print axioms fill
end LangtonsAnt.Pigment.Echo
