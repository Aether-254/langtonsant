import LocalPaired

/-!
# A weighted charge for every actually crossed cut

For a cutoff d columns behind the endpoint, let `toll d` be the sum of
the entry surcharges accumulated across the last d+1 cuts. Its slope
changes at the frontiers reached by the finite replay. Charging directly
to the disjoint lists of eastward steps retains the exact initial offset.
-/

namespace LangtonsAnt.WhiteBarrier.RecordDelay.Paired
open EastExcursionReplay

variable {s : State} {X B : Int} {N : Nat}

def toll (d : Int) : Int :=
  if d < 1 then 0
  else if d < 2 then d
  else if d < 3 then 2*d-1
  else if d < 5 then 3*d-3
  else if d < 6 then 4*d-7
  else if d < 7 then 6*d-17
  else if d < 13 then 8*d-29
  else if d < 14 then 11*d-65
  else if d < 15 then 12*d-78
  else 13*d-92

theorem toll_linear (d : Int) : 13*d-92 ≤ toll d := by
  unfold toll
  repeat' first | omega | split

set_option maxHeartbeats 2000000 in
theorem step_toll {n : Nat} {d : Int} (h1 : 1 ≤ n)
    (h2 : 1 ≤ d → 2 ≤ n)
    (h3 : 2 ≤ d → 3 ≤ n)
    (h4 : 3 ≤ d → 4 ≤ n)
    (h5 : 5 ≤ d → 5 ≤ n)
    (h7 : 6 ≤ d → 7 ≤ n)
    (h9 : 7 ≤ d → 9 ≤ n)
    (h12 : 13 ≤ d → 12 ≤ n)
    (h13 : 14 ≤ d → 13 ≤ n)
    (h14 : 15 ≤ d → 14 ≤ n) :
    1 + toll d ≤ n + toll (d-1) := by
  unfold toll
  repeat' first | omega | split

private theorem one_entry (h0 : s.pos.1 < X) (he : X ≤ (run s N).pos.1) :
    1 ≤ (eastEntries X s N).length := by
  obtain ⟨t,ht,hx,hmin⟩ := least_witness (fun t => East X (run s t)) N he
  have hp : t ≠ 0 := by
    intro h
    rw [h,run_zero] at hx
    change X ≤ s.pos.1 at hx
    omega
  obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
  have hm : j ∈ eastEntries X s N :=
    mem_eastEntries.mpr ⟨by omega,hmin j (by omega),hx⟩
  exact List.length_pos_of_mem hm

theorem pay_toll (hw : s.pos.1 < X) (he : X ≤ (run s N).pos.1)
    (hcut : ∀ x, X ≤ x → x ≤ (run s N).pos.1 →
      1 + toll ((run s N).pos.1-x) ≤
        ((eastEntries x s N).length:Int) + toll ((run s N).pos.1-x-1)) :
    2*((run s N).pos.1-s.pos.1) + 4*toll ((run s N).pos.1-X) ≤ (N:Int)+1 := by
  let y := (run s N).pos.1
  let P (x : Int) := toll (y-max X x)
  have per (x : Int) (hx : s.pos.1 < x) (hy : x ≤ y) :
      1 + P x ≤ ((eastEntries x s N).length:Int) + P (x+1) := by
    dsimp only [P]
    by_cases h : X ≤ x
    · rw [Int.max_eq_right h,Int.max_eq_right (by omega : X ≤ x+1),
        show y-(x+1) = y-x-1 by omega]
      exact hcut x h hy
    · rw [Int.max_eq_left (by omega : x ≤ X),Int.max_eq_left (by omega : x+1 ≤ X)]
      have := one_entry (N:=N) hx hy
      omega
  have acc (n : Nat) (hn : s.pos.1+n ≤ y) :
      (n:Int) + P (s.pos.1+1) ≤
        ((series s N (s.pos.1+1) n).length:Int) + P (s.pos.1+1+n) := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      specialize ih (by omega)
      have hp := per (s.pos.1+1+n) (by omega) (by omega)
      rw [series,List.length_append,
        show s.pos.1+1+((n+1:Nat):Int) = s.pos.1+1+n+1 by omega]
      omega
  let d := (y-s.pos.1).toNat
  have hd : (d:Int) = y-s.pos.1 := by dsimp [d,y]; omega
  have htel := acc d (by omega)
  have hstart : P (s.pos.1+1) = toll (y-X) := by
    dsimp only [P]
    rw [Int.max_eq_left (by omega : s.pos.1+1 ≤ X)]
  have hlast : P (s.pos.1+1+d) = 0 := by
    dsimp only [P]
    have hxy : X ≤ y := he
    rw [Int.max_eq_right (by omega : X ≤ s.pos.1+1+d),
      show y-(s.pos.1+1+d) = -1 by omega]
    decide
  rw [hstart,hlast] at htel
  have hs := series_length s N (s.pos.1+1) d
  have hc := east_charge s N
  have hb (u : State) : 0 ≤ hbit u ∧ hbit u ≤ 1 := by
    unfold hbit
    split <;> omega
  have hb0 := hb s
  have hb1 := hb (run s N)
  dsimp only [y] at hd htel
  omega

#print axioms toll_linear
#print axioms step_toll
#print axioms pay_toll

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/- The early windows first used a common cutoff of seven. Recheck
only the cheap small layers at the precise individual cutoffs. -/
private theorem okShort0 : d0.all (guardNat 1 1 (holds d1)) = true := by
  decide +kernel

theorem short1 (a : Local.Window s X B N)
    (hend : X+1 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 1 (holds d1) := by
  have h := Local.start (T:=d0) a (by decide +kernel)
  exact nextNat (limit:=1) (k:=1) a hg hend h okShort0

private theorem okShort1 : d1.all (guardNat 2 3 (holds d2)) = true := by
  decide +kernel

theorem short2 (a : Local.Window s X B N)
    (hend : X+2 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 2 (holds d2) := by
  have h := short1 a (by omega) hg
  exact nextNat (limit:=2) (k:=3) a hg hend h okShort1

private theorem okShort2 : d2.all (guardNat 3 9 (holds d3)) = true := by
  decide +kernel

theorem short3 (a : Local.Window s X B N)
    (hend : X+3 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 3 (holds d3) := by
  have h := short2 a (by omega) hg
  exact nextNat (limit:=3) (k:=9) a hg hend h okShort2

private theorem okShort3 : d3.all (guardNat 5 19 (holds d4)) = true := by
  decide +kernel

theorem short4 (a : Local.Window s X B N)
    (hend : X+5 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 4 (holds d4) := by
  have h := short3 a (by omega) hg
  exact nextNat (limit:=5) (k:=19) a hg hend h okShort3

private theorem okShort4 : d4.all (guardNat 6 35 (holds d5)) = true := by
  decide +kernel

theorem short5 (a : Local.Window s X B N)
    (hend : X+6 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 5 (holds d5) := by
  have h := short4 a (by omega) hg
  exact nextNat (limit:=6) (k:=35) a hg hend h okShort4

private theorem okShort5 : d5.all (guardNat 6 35 (holds d6)) = true := by
  decide +kernel

theorem short6 (a : Local.Window s X B N)
    (hend : X+6 ≤ (run s N).pos.1) (hg : Local.noSeed X true B s N) :
    Waiting s X B N 6 (holds d6) := by
  have h := short5 a (by omega) hg
  exact nextNat (limit:=6) (k:=35) a hg hend h okShort5

#print axioms short6

end LangtonsAnt.WhiteBarrier.RecordDelay.Paired
