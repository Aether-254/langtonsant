import FreshFlight
import DiagonalCutPumping

/-!
# Entries and elapsed time at a fresh, unbounded-height cut

All claims here concern a finite prefix. In particular, the colors
strictly west of the cut are arbitrary. No assumptions are made about
the continuation of the trajectory.
-/

namespace LangtonsAnt.FreshPieces
open EastExcursionReplay

variable {s : State} {X Y : Int} {N n : Nat}

private theorem entry {t : Nat} (he : X ≤ (run s N).pos.1)
    (ht : t ≤ N) (hw : (run s t).pos.1 < X) :
    ∃ e, t ≤ e ∧ e+1 ≤ N ∧ Crossing X s e ∧
      Boards X (run s t).board (run s (e+1)).board := by
  let u := run s t
  have he' : East X (run u (N-t)) := by
    dsimp only [u]
    rw [←run_add,Nat.add_sub_of_le ht]
    exact he
  obtain ⟨k,hk,hkin,hmin⟩ := least_witness (fun k => East X (run u k)) (N-t) he'
  have hkp : k ≠ 0 := by
    intro h0
    rw [h0,run_zero] at hkin
    change X ≤ (run s t).pos.1 at hkin
    omega
  obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
  have hgap := west_gap_preserves u (i+1) hmin
  have hre (j : Nat) : run u j = run s (t+j) := (run_add s t j).symm
  rw [hre,←Nat.add_assoc] at hkin hgap
  refine ⟨t+i,by omega,by omega,⟨?_,hkin⟩,hgap⟩
  rw [←hre i]
  exact hmin _ (by omega)

private theorem waiting (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (hn : n ≤ 6) (he : X+reach n < (run s N).pos.1) :
    ∃ t, t ≤ N ∧ (run s t).pos.1 < X ∧
      Packed catalog X (axisParity s) n (run s t).board ∧
      ∃ es : List Nat, es.length=n ∧ es.Nodup ∧ ∀ i ∈ es, i<t ∧ Crossing X s i := by
  induction n with
  | zero =>
    refine ⟨0,Nat.zero_le _,hx,?_,[],rfl,by simp,by simp⟩
    intro _
    exact ⟨_,.nil,fun r hr => by simp [hw r hr]⟩
  | succ n ih =>
    have hreach : reach n ≤ reach (n+1) := reach_mono (by omega)
    have h0 : 0 ≤ reach (n+1) := by unfold reach; split <;> first | omega | split <;> omega
    obtain ⟨t,ht,htx,hp,es,hl,hnd,hs⟩ := ih (by omega) (by omega)
    obtain ⟨e,h₁,h₂,hc,hb⟩ := entry (X:=X) (by omega) ht htx
    have hp' : Packed catalog X (axisParity s) n (run s (e+1)).board := by
      intro hk
      obtain ⟨P,ha,ha'⟩ := hp hk
      exact ⟨P,ha,fun r hr => by rw [←hb r hr]; exact ha' r hr⟩
    obtain ⟨hxe,hde⟩ := crossing_pose hc
    obtain ⟨u,hu,hu',hux,hup⟩ :=
      launch hp' (congrArg Prod.fst hxe) hde (by omega) h₂ he
    refine ⟨u,hu',hux,hup,e::es,by simp [hl],?_,?_⟩
    · exact List.nodup_cons.mpr ⟨fun he' => by have := (hs e he').1; omega,hnd⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hi
      · exact ⟨by omega,hc⟩
      · have := hs _ hi
        exact ⟨by omega,this.2⟩

theorem entries (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (hn : n ≤ 6) (he : X+reach n < (run s N).pos.1) :
    n+1 ≤ (eastEntries X s N).length := by
  obtain ⟨t,ht,htx,_,es,hl,hnd,hs⟩ := waiting hx hw hn he
  have h0 : -1 ≤ reach n := by unfold reach; split <;> first | omega | split <;> omega
  obtain ⟨e,h₁,h₂,hc,_⟩ := entry (X:=X) (by omega) ht htx
  have hd : (e::es).Nodup := List.nodup_cons.mpr
    ⟨fun he' => by have := (hs e he').1; omega,hnd⟩
  have hsub : e::es ⊆ eastEntries X s N := by
    intro j hj
    apply mem_eastEntries.mpr
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨by omega,hc⟩
    · have := hs _ hj
      exact ⟨by omega,this.2⟩
  simpa only [List.length_cons,hl] using hd.length_le_of_subset hsub

theorem seven_entries (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+8 ≤ (run s N).pos.1) :
    7 ≤ (eastEntries X s N).length := by
  exact entries hx hw (by decide : 6 ≤ 6) (by rw [show reach 6=7 by decide]; omega)

/-- East entries in the n consecutive cuts ending at Y. -/
def total (s : State) (N : Nat) (Y : Int) : Nat → Nat
  | 0 => 0
  | n+1 => total s N Y n + (eastEntries (Y-n) s N).length

def phase (s : State) : Int := if s.dir.horizontal then 1 else 0

private theorem clock_step (s : State) :
    4 * (if s.pos.1 < (step s).pos.1 then (1:Int) else 0) + 2*s.pos.1 + phase s =
      1 + 2*(step s).pos.1 + phase (step s) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [phase,step,turn,hd,hc,Direction.horizontal,Direction.left,Direction.right,move] <;> omega

private theorem gain (s : State) (N : Nat) (Y : Int) (n : Nat) :
    total s (N+1) Y n ≤ total s N Y n +
      if (run s N).pos.1 < (step (run s N)).pos.1 ∧ Y-n < (step (run s N)).pos.1
      then 1 else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := show (eastEntries (Y-n) s (N+1)).length =
        (eastEntries (Y-n) s N).length +
          if (run s N).pos.1 < Y-n ∧ Y-n ≤ (step (run s N)).pos.1 then 1 else 0 from by
      by_cases he : (run s N).pos.1 < Y-n ∧ Y-n ≤ (step (run s N)).pos.1 <;>
        simp [eastEntries,List.range_succ,run_succ,he]
    have hm : (step (run s N)).pos.1 ≤ (run s N).pos.1+1 := by
      unfold step
      dsimp
      cases turn ((run s N).board (run s N).pos) (run s N).dir <;> simp [move] <;> omega
    rw [total,total,h]
    split at ih <;> split <;> split <;> omega

theorem clock (s : State) (N : Nat) (Y : Int) (n : Nat) :
    4*(total s N Y n:Int) + 2*s.pos.1 + phase s ≤
      (N:Int)+2*(run s N).pos.1 + phase (run s N) := by
  induction N with
  | zero =>
    have hz : total s 0 Y n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [total,ih,eastEntries]
    simp [hz]
  | succ N ih =>
    have hs := clock_step (run s N)
    have hg := gain s N Y n
    rw [run_succ]
    split at hs <;> split at hg <;> omega

/-- The first eight cuts, from the endpoint back, contribute at least
1, 2, 3, 4, 4, 4, 5, 5 entries. Each further fresh cut contributes seven. -/
def due : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 6
  | 4 => 10
  | 5 => 14
  | 6 => 18
  | 7 => 23
  | n+8 => 28+7*n

theorem due_bound (n : Nat) : 7*n ≤ due n + 28 := by
  obtain h|h := Nat.lt_or_ge n 8
  · have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    rw [due]
    omega

theorem due_step (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X+n=(run s N).pos.1) :
    due (n+1) ≤ due n + (eastEntries X s N).length := by
  have pay (k : Nat) (hk : k≤6) (hl : reach k < (n:Int)) :=
    entries (N:=N) hx hw hk (by omega)
  obtain h|h := Nat.lt_or_ge n 8
  · have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have := pay 0 (by decide) (by decide); simp only [due]; omega
    · have := pay 1 (by decide) (by decide); simp only [due]; omega
    · have := pay 2 (by decide) (by decide); simp only [due]; omega
    · have := pay 3 (by decide) (by decide); simp only [due]; omega
    · have := pay 3 (by decide) (by decide); simp only [due]; omega
    · have := pay 3 (by decide) (by decide); simp only [due]; omega
    · have := pay 4 (by decide) (by decide); simp only [due]; omega
    · have := pay 4 (by decide) (by decide); simp only [due]; omega
  · have hc := seven_entries (N:=N) hx hw (by omega)
    obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    rw [show m+8+1=m+1+8 by omega,due,due]
    omega

private theorem total_lower
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : Y=(run s N).pos.1) {m : Nat} (hm : X+m=Y+1)
    (hn : s.pos.1+n ≤ Y) :
    due (min n m) + (n-m) ≤ total s N Y n := by
  induction n with
  | zero => simp [due,total]
  | succ n ih =>
    specialize ih (by omega)
    rw [total]
    by_cases hl : n < m
    · have h := due_step (X:=Y-n) (N:=N) (n:=n) (s:=s) (by omega)
        (fun r hr => hw r (by omega)) (by omega)
      rw [Nat.min_eq_left (by omega : n ≤ m)] at ih
      rw [Nat.min_eq_left (by omega : n+1 ≤ m)]
      omega
    · have h0 : (run s 0).pos.1 < Y-n := by rw [run_zero]; omega
      obtain ⟨e,_,h₂,hc,_⟩ := entry (N:=N) (X:=Y-n) (by omega) (Nat.zero_le N) h0
      have h₁ := List.length_pos_of_mem
        (mem_eastEntries.mpr (show e<N ∧ Crossing (Y-n) s e from ⟨by omega,hc⟩))
      rw [Nat.min_eq_right (by omega : m ≤ n)] at ih
      rw [Nat.min_eq_right (by omega : m ≤ n+1)]
      omega

theorem fresh_delay (hx : s.pos.1 < X)
    (hw : ∀ r : Point, X ≤ r.1 → s.board r=false)
    (he : X ≤ (run s N).pos.1) :
    2*((run s N).pos.1-s.pos.1)+24*((run s N).pos.1-X) ≤ (N:Int)+89 := by
  let Y := (run s N).pos.1
  let n := (Y-s.pos.1).toNat
  let m := (Y-X+1).toNat
  have hm : X+m=Y+1 := by dsimp [m,Y]; omega
  have hn : s.pos.1+n=Y := by dsimp [n,Y]; omega
  have h := total_lower hw (N:=N) rfl hm (Int.le_of_eq hn)
  rw [Nat.min_eq_right (by omega : m ≤ n)] at h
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
    26*((run s N).pos.1-X) ≤ (N:Int)+87 := by
  by_cases he : X ≤ (run s N).pos.1
  · have := fresh_delay hx hw he
    omega
  · omega

#print axioms entries
#print axioms seven_entries
#print axioms fresh_delay
#print axioms fresh_rate

end LangtonsAnt.FreshPieces
