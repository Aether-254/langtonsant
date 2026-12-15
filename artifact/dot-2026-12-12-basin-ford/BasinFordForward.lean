import BasinFordLedger

/-!
# Ballistic motion after entering a sparse ray

No periodicity is used in the propagation step. Unbounded eastward
excursions and at most two distinct heights at every sufficiently
far east column suffice.
-/
namespace LangtonsAnt.Basin.Ford
open Tier Spray Ripple.Fibre

def Unbounded (s : State) := ∀ X : Int, ∃ N : Nat, X<(run s N).pos.1

def Forward (s : State) (t : Nat) :=
  ∀ k : Nat, (run s (t+2*k)).dir=.east ∧
    (run s (t+2*k)).pos.1=(run s t).pos.1+k

variable {s : State} {v : Point} {P t : Nat} {X : Int}

theorem eastward (h : HighwayFrom s 0 P v) (hv : 0<v.1) : Unbounded s := by
  intro x
  exact ⟨_,by have := step_bound h hv (x-s.pos.1+1).toNat;exact Int.lt_of_lt_of_le (by omega) this⟩

theorem first_heading (hw : s.pos.1<X) (hf : First s X t) : (run s t).dir=.east := by
  have hx := hf.1
  have h0 : t≠0 := by intro h;rw [h,run_zero] at hx;omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hi := hf.2 i (by omega)
  simp only [run_succ,step] at hx ⊢
  cases hh : turn ((run s i).board (run s i).pos) (run s i).dir <;>
    simp only [hh,move] at hx ⊢ <;> first | rfl | omega

theorem march (hw : s.pos.1<X) (hu : Unbounded s) (hs : ∀ Y, X≤Y → Sparse s Y) :
    ∃ t, Forward s t := by
  obtain ⟨N,hN⟩ := hu X
  obtain ⟨t,_,ht⟩ := Spray.crossing hw (by omega : X≤(run s N).pos.1)
  refine ⟨t,?_⟩
  intro k
  induction k with
  | zero => exact ⟨first_heading hw ht,by simp⟩
  | succ k ih =>
    let Y := (run s (t+2*k)).pos.1
    have hx : X≤Y := by unfold Y;rw [ih.2,ht.1];omega
    obtain ⟨n,hn⟩ := hu Y
    have hd : (run s (t+2*k)).dir.horizontal=true := by rw [ih.1];rfl
    have hh := (hs Y hx).crosses (by omega) hn rfl hd
    rw [ih.1] at hh
    rw [show t+2*k.succ=t+2*k+2 by omega]
    refine ⟨hh.1,?_⟩
    rw [hh.2,move]
    dsimp only
    rw [ih.2]
    omega

theorem equality_march (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hk : (rankZeroReps P (readColor s)).length≤2*v.1.natAbs) : ∃ t, Forward s t := by
  apply march (X:=s.pos.1+(2*P*P:Nat)+1) (by omega) (eastward h hv)
  intro Y hY
  apply sparse h hp hv hk
  intro i hi
  have := prefix_bound s i
  omega

theorem Forward.period (hf : Forward s t) (h : HighwayFrom s 0 P v) :
    P=2*v.1.natAbs := by
  have hh := (hf P).2
  rw [show t+2*P=t+P+P by omega,(h _ (Nat.zero_le _)).1] at hh
  dsimp only at hh
  rw [(h _ (Nat.zero_le _)).1] at hh
  dsimp only at hh
  omega

theorem rigidity (h : HighwayFrom s 0 P v) (hp : 0<P) (hv : 0<v.1)
    (hk : (rankZeroReps P (readColor s)).length≤2*v.1.natAbs) :
    P=2*v.1.natAbs := by
  obtain ⟨_,hf⟩ := equality_march h hp hv hk
  exact hf.period h

end LangtonsAnt.Basin.Ford
