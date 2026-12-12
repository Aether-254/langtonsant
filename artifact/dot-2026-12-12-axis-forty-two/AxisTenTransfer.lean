import AxisTenFlight

/-!
# An eleven-entry average on fresh cuts

Entries 13 and 14 can help with the bill two cuts behind.
Entries 12 and 15 through 17 can help five cuts behind.
These two lists are disjoint and lie strictly above eleven.
-/

namespace LangtonsAnt.FreshPieces.Tenth
open EastExcursionReplay

variable {s : State} {X Y : Int} {N n t : Nat}

private theorem tick {e : Nat} (hc : Crossing X s e) (ht : t ≤ e) :
    (eastEntries X s t).length+1 ≤ (eastEntries X s (e+1)).length := by
  have hnd : (eastEntries X s t).Nodup := List.filter_sublist.nodup List.nodup_range
  have hd : (e::eastEntries X s t).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by have := (mem_eastEntries.mp h).1; omega,hnd⟩
  have hsub : e::eastEntries X s t ⊆ eastEntries X s (e+1) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact mem_eastEntries.mpr ⟨by omega,hc⟩
    · obtain ⟨hn,h⟩ := mem_eastEntries.mp hi
      exact mem_eastEntries.mpr ⟨by omega,h⟩
  exact hd.length_le_of_subset hsub

private theorem collect (he : X+13 ≤ (run s N).pos.1)
    (hn : n ≤ 10) (ht : t≤N) (hw : (run s t).pos.1 < X)
    (hp : Packed X (axisParity s) n (count s t (X+2)) (count s t (X+5)) (run s t).board)
    (hcnt : n ≤ (eastEntries X s t).length)
    (hcheap : (eastEntries X s N).length + credit₂ (count s N (X+2)) +
      credit₅ (count s N (X+5)) < 11) :
    11 ≤ (eastEntries X s N).length := by
  generalize hlen : 10-n=k
  induction k generalizing n t with
  | zero =>
    obtain ⟨e,h₁,h₂,hc,_⟩ := entry (N:=N) (by omega) ht hw
    have := credit_bound h₂ (tick hc h₁)
    omega
  | succ k ih =>
    obtain ⟨e,h₁,h₂,hc,hb⟩ := entry (N:=N) (by omega) ht hw
    have hp' : Packed X (axisParity s) n (count s (e+1) (X+2))
        (count s (e+1) (X+5)) (run s (e+1)).board := by
      intro hk
      obtain ⟨r₂,r₅,P,hfee₂,hfee₅,ha,ha'⟩ := hp hk
      have := counts_mono s (X+2) (t:=t) (N:=e+1) (by omega)
      have := counts_mono s (X+5) (t:=t) (N:=e+1) (by omega)
      exact ⟨r₂,r₅,P,by omega,by omega,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    obtain ⟨hxe,hde⟩ := crossing_pose hc
    have htick := tick hc h₁
    have hfinal := credit_bound h₂ htick
    obtain ⟨u,hu,hu',hux,hup⟩ :=
      launch hp' (congrArg Prod.fst hxe) hde (by omega) h₂ (by omega) he
    have := credit_bound hu htick
    exact ih (n:=n+1) (by omega) hu' hux hup (by omega) (by omega)

theorem transfer (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+13 ≤ (run s N).pos.1) :
    11 ≤ (eastEntries X s N).length + credit₂ (eastEntries (X+2) s N).length +
      credit₅ (eastEntries (X+5) s N).length := by
  apply Nat.le_of_not_lt
  intro hp
  have hzero : Packed X (axisParity s) 0 (count s 0 (X+2)) (count s 0 (X+5)) (run s 0).board := by
    intro _
    exact ⟨0,0,_,Nat.zero_le _,Nat.zero_le _,.nil,fun r hr => by simp [hw r hr]⟩
  have h := collect he (by decide : 0≤10) (Nat.zero_le N) hx hzero (Nat.zero_le _) hp
  omega

theorem eleven_transfer (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+13 ≤ (run s N).pos.1) :
    11 ≤ (eastEntries X s N).length ∨
      13 ≤ (eastEntries (X+2) s N).length ∨ 12 ≤ (eastEntries (X+5) s N).length := by
  have := transfer hx hw he
  unfold credit₂ credit₅ at this
  omega

theorem disjoint_credit (e : Nat) : credit₂ e+credit₅ e ≤ e-11 := by
  unfold credit₂ credit₅
  omega

def surplus (fee : Nat → Nat) (s : State) (N : Nat) (X : Int) : Nat :=
  if X ≤ (run s N).pos.1 then fee (eastEntries X s N).length else 0

def reserve (fee : Nat → Nat) (s : State) (N : Nat) (X : Int) : Nat → Nat
  | 0 => 0
  | n+1 => reserve fee s N (X+1) n + surplus fee s N X

theorem reserve_shift (fee : Nat → Nat) (s : State) (N : Nat) (X : Int) (n : Nat) :
    reserve fee s N (X+1) n + surplus fee s N X =
      reserve fee s N X n + surplus fee s N (X+n) := by
  induction n generalizing X with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve,reserve,show X+((n+1:Nat):Int) = X+1+n by omega]
    have := ih (X+1)
    omega

theorem reserve_empty (fee : Nat → Nat) (he : (run s N).pos.1<X) (n : Nat) :
    reserve fee s N X n = 0 := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    have hs : surplus fee s N X = 0 := by unfold surplus; split <;> omega
    rw [reserve,hs,ih (by omega)]

def balance (s : State) (N : Nat) (X : Int) : Nat :=
  reserve credit₂ s N X 2 + reserve credit₅ s N X 5

theorem balance_shift (s : State) (N : Nat) (X : Int) :
    balance s N (X+1) + surplus credit₂ s N X + surplus credit₅ s N X =
      balance s N X + surplus credit₂ s N (X+2) + surplus credit₅ s N (X+5) := by
  have h₂ := reserve_shift credit₂ s N X 2
  have h₅ := reserve_shift credit₅ s N X 5
  rw [show ((2:Nat):Int)=2 by rfl] at h₂
  rw [show ((5:Nat):Int)=5 by rfl] at h₅
  unfold balance
  omega

theorem balance_empty (he : (run s N).pos.1<X) : balance s N X = 0 := by
  rw [balance,reserve_empty credit₂ he,reserve_empty credit₅ he]

private theorem due_succ (n : Nat) :
    due (n+1) ≤ due n + 7 ∧ (8≤n → due (n+1) = due n + 7) := by
  obtain h|h := Nat.lt_or_ge n 8
  · have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    rw [show m+8+1=m+1+8 by omega,due,due]
    omega

theorem toll (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+n=(run s N).pos.1) :
    due (n+1)+4*(n+1-13)+surplus credit₂ s N X+surplus credit₅ s N X ≤
      due n+4*(n-13)+(eastEntries X s N).length+
        surplus credit₂ s N (X+2)+surplus credit₅ s N (X+5) := by
  have h := due_step hx hw he
  have h₁ := (due_succ n).1
  have hdis := disjoint_credit (eastEntries X s N).length
  unfold surplus
  simp only [ite_eq_left (by omega : X ≤ (run s N).pos.1)]
  by_cases hshort : n<13
  · omega
  have h₃ := transfer (N:=N) hx hw (by omega)
  rw [ite_eq_left (by omega : X+2 ≤ (run s N).pos.1),
      ite_eq_left (by omega : X+5 ≤ (run s N).pos.1)]
  omega

theorem fresh_total (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : Y=(run s N).pos.1) (hn : X+n ≤ Y+1) :
    due n+4*(n-13)+balance s N (Y-n+1) ≤ total s N Y n := by
  induction n with
  | zero =>
    rw [balance_empty (by omega)]
    simp [due,total]
  | succ n ih =>
    specialize ih (by omega)
    have hp := toll (s:=s) (X:=Y-n) (n:=n) (N:=N) (by omega)
      (fun r hr => hw r (by omega)) (by omega)
    have hs := balance_shift s N (Y-n)
    rw [total,show Y-((n+1:Nat):Int)+1=Y-n by omega]
    omega

private theorem extend (he : Y=(run s N).pos.1) {m : Nat}
    (hn : s.pos.1+n≤Y) (hm : m≤n) :
    total s N Y m + (n-m) ≤ total s N Y n := by
  induction n with
  | zero =>
    have h : m=0 := by omega
    subst m; omega
  | succ n ih =>
    by_cases hlt : m≤n
    · specialize ih (by omega) hlt
      have h0 : (run s 0).pos.1 < Y-n := by rw [run_zero]; omega
      obtain ⟨e,_,h₂,hc,_⟩ := entry (N:=N) (X:=Y-n) (by omega) (Nat.zero_le N) h0
      have h₁ := List.length_pos_of_mem
        (mem_eastEntries.mpr (show e<N ∧ Crossing (Y-n) s e from ⟨by omega,hc⟩))
      rw [total]
      omega
    · have h : m=n+1 := by omega
      rw [h]; omega

theorem fresh_delay (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X ≤ (run s N).pos.1) :
    2*((run s N).pos.1-s.pos.1)+40*((run s N).pos.1-X) ≤ (N:Int)+281 := by
  let Y := (run s N).pos.1
  let n := (Y-s.pos.1).toNat
  let m := (Y-X+1).toNat
  have hm : X+m=Y+1 := by dsimp [m,Y]; omega
  have hn : s.pos.1+n=Y := by dsimp [n,Y]; omega
  have h₁ := fresh_total (s:=s) (N:=N) hx hw rfl (Int.le_of_eq hm)
  have h₂ := extend (N:=N) (Y:=Y) (m:=m) rfl (Int.le_of_eq hn) (by omega)
  have hfee := due_bound m
  have htime := clock s N Y n
  have hph (u : State) : 0 ≤ phase u ∧ phase u ≤ 1 := by
    unfold phase
    split <;> omega
  have h0 := hph s
  have h1 := hph (run s N)
  dsimp only [Y] at *
  omega

theorem fresh_rate (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false) (N : Nat) :
    42*((run s N).pos.1-X) ≤ (N:Int)+279 := by
  by_cases he : X ≤ (run s N).pos.1
  · have := fresh_delay hx hw he
    omega
  · omega

#print axioms transfer
#print axioms eleven_transfer
#print axioms fresh_delay
#print axioms fresh_rate
end LangtonsAnt.FreshPieces.Tenth
