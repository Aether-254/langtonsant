import NineFlight

/-!
# A two-cut transfer for a fresh unbounded-height half-plane

Two copies of every missing entry below ten can be paid by surplus
entries at offsets two and three. A finite balance rolls those fees
over the whole interval of fresh cuts.
-/

namespace LangtonsAnt.FreshPieces.Nine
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

private theorem collect (he : X+11 ≤ (run s N).pos.1)
    (hn : n ≤ 9) (ht : t≤N) (hw : (run s t).pos.1 < X)
    (hp : Packed X (axisParity s) n (income X s t) (run s t).board)
    (hcnt : n ≤ (eastEntries X s t).length)
    (hcheap : 2*(eastEntries X s N).length + income X s N < 40) :
    10 ≤ (eastEntries X s N).length := by
  generalize hlen : 9-n=k
  induction k generalizing n t with
  | zero =>
    obtain ⟨e,h₁,h₂,hc,_⟩ := entry (N:=N) (by omega) ht hw
    have := credit_bound h₂ (tick hc h₁)
    omega
  | succ k ih =>
    obtain ⟨e,h₁,h₂,hc,hb⟩ := entry (N:=N) (by omega) ht hw
    have hp' : Packed X (axisParity s) n (income X s (e+1)) (run s (e+1)).board := by
      intro hk
      obtain ⟨w,P,hfee,ha,ha'⟩ := hp hk
      have := income_mono X s (t:=t) (N:=e+1) (by omega)
      exact ⟨w,P,by omega,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    obtain ⟨hxe,hde⟩ := crossing_pose hc
    have htick := tick hc h₁
    have hfinal := credit_bound h₂ htick
    obtain ⟨u,hu,hu',hux,hup⟩ :=
      launch hp' (congrArg Prod.fst hxe) hde (by omega) h₂ (by omega) he
    have := credit_bound hu htick
    exact ih (n:=n+1) (by omega) hu' hux hup (by omega) (by omega)

theorem transfer (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+11 ≤ (run s N).pos.1) :
    10 ≤ (eastEntries X s N).length ∨
      40 ≤ 2*(eastEntries X s N).length +
        (eastEntries (X+2) s N).length + (eastEntries (X+3) s N).length := by
  by_cases hp : 2*(eastEntries X s N).length + income X s N < 40
  · have hzero : Packed X (axisParity s) 0 (income X s 0) (run s 0).board := by
      intro _
      exact ⟨0,_,Nat.zero_le _,.nil,fun r hr => by simp [hw r hr]⟩
    exact .inl (collect he (by decide : 0≤9) (Nat.zero_le N) hx hzero (Nat.zero_le _) hp)
  · unfold income at hp; right; omega

theorem ten_transfer (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+11 ≤ (run s N).pos.1) :
    10 ≤ (eastEntries X s N).length ∨
      11 ≤ (eastEntries (X+2) s N).length ∨ 11 ≤ (eastEntries (X+3) s N).length := by
  have := transfer hx hw he
  omega

def surplus (s : State) (N : Nat) (X : Int) : Nat :=
  if X ≤ (run s N).pos.1 then (eastEntries X s N).length - 10 else 0

def balance (s : State) (N : Nat) (X : Int) : Nat :=
  2*surplus s N X + 2*surplus s N (X+1) + surplus s N (X+2)

theorem balance_shift (s : State) (N : Nat) (X : Int) :
    balance s N (X+1) + 2*surplus s N X =
      balance s N X + surplus s N (X+2) + surplus s N (X+3) := by
  unfold balance
  rw [show X+1+1=X+2 by omega,show X+1+2=X+3 by omega]
  omega

theorem balance_empty (he : (run s N).pos.1<X) : balance s N X = 0 := by
  have hs (Z : Int) (hz : X≤Z) : surplus s N Z=0 := by unfold surplus; split <;> omega
  rw [balance,hs X (by omega),hs _ (by omega),hs _ (by omega)]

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
    2*due (n+1)+6*(n+1-11)+2*surplus s N X ≤
      2*due n+6*(n-11)+2*(eastEntries X s N).length+
        surplus s N (X+2)+surplus s N (X+3) := by
  have h := due_step hx hw he
  have h₁ := (due_succ n).1
  by_cases hshort : n<11
  · have hs : surplus s N X = (eastEntries X s N).length-10 := by
      unfold surplus; rw [ite_eq_left (by omega)]
    rw [hs]
    omega
  have h₃ := transfer (N:=N) hx hw (by omega)
  unfold surplus
  rw [ite_eq_left (by omega : X ≤ (run s N).pos.1),
      ite_eq_left (by omega : X+2 ≤ (run s N).pos.1),
      ite_eq_left (by omega : X+3 ≤ (run s N).pos.1)]
  omega

theorem fresh_total (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : Y=(run s N).pos.1) (hn : X+n ≤ Y+1) :
    2*due n+6*(n-11)+balance s N (Y-n+1) ≤ 2*total s N Y n := by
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
    2*((run s N).pos.1-s.pos.1)+36*((run s N).pos.1-X) ≤ (N:Int)+209 := by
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
    38*((run s N).pos.1-X) ≤ (N:Int)+207 := by
  by_cases he : X ≤ (run s N).pos.1
  · have := fresh_delay hx hw he
    omega
  · omega

#print axioms transfer
#print axioms ten_transfer
#print axioms fresh_delay
#print axioms fresh_rate
end LangtonsAnt.FreshPieces.Nine
