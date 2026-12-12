import PeriodCutHistogram
import NineTransfer

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

private def allEast (s : State) (N : Nat) : List Nat :=
  (List.range N).filter fun i => decide ((run s (i+1)).dir=.east)

private theorem allEast_one (s : State) (n : Nat) :
    (allEast s (n+1)).length=(allEast s n).length+
      if (run s (n+1)).dir=.east then 1 else 0 := by
  unfold allEast
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases he : (run s (n+1)).dir=.east <;> simp [-run_succ,he]

private theorem east_clock_step (s : State) :
    4*(if (step s).dir=.east then (1:Int) else 0)+2*s.pos.1+phase s =
      1+2*(step s).pos.1+phase (step s) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [step,phase,turn,hd,hc,Direction.left,Direction.right,Direction.horizontal,move] <;> omega

private theorem allEast_clock (s : State) (N : Nat) :
    4*((allEast s N).length:Int)+2*s.pos.1+phase s =
      (N:Int)+2*(run s N).pos.1+phase (run s N) := by
  induction N with
  | zero => simp [allEast]
  | succ N ih =>
    have h := east_clock_step (run s N)
    rw [allEast_one]
    change 4*(↑((allEast s N).length +
        if (step (run s N)).dir=.east then (1:Nat) else 0):Int)+2*s.pos.1+phase s =
      (↑(N+1):Int)+2*(step (run s N)).pos.1+phase (step (run s N))
    by_cases he : (step (run s N)).dir=.east <;> simp [he] at h ⊢ <;> omega

private theorem three_phase_budget {s : State} {y : Int}
    (h : HighwayFrom s 0 114 (3,y)) (c : Int) :
    (cutPhases s 114 c true).length + (cutPhases s 114 (c+1) true).length +
      (cutPhases s 114 (c+2) true).length ≤ 30 := by
  let a := cutPhases s 114 c true
  let b := cutPhases s 114 (c+1) true
  let d := cutPhases s 114 (c+2) true
  have hnd (z : Int) : (cutPhases s 114 z true).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  have hd (x y : Int) (hne : x%3≠y%3) (i : Nat) (hi : i∈cutPhases s 114 x true)
      (j : Nat) (hj : j∈cutPhases s 114 y true) : i≠j := by
    intro hij
    subst j
    exact hne ((mem_phases.1 hi).2.2.symm.trans (mem_phases.1 hj).2.2)
  have hab : (a++b).Nodup := List.nodup_append.2 ⟨hnd _,hnd _,hd _ _ (by omega)⟩
  have hall : (a++b++d).Nodup := by
    refine List.nodup_append.2 ⟨hab,hnd _,?_⟩
    intro i hi j hj
    rcases List.mem_append.1 hi with hi | hi
    · exact hd _ _ (by omega : c%3≠(c+2)%3) i hi j hj
    · exact hd _ _ (by omega : (c+1)%3≠(c+2)%3) i hi j hj
  have hsub : a++b++d⊆allEast s 114 := by
    intro i hi
    have hv (z : Int) (hi : i∈cutPhases s 114 z true) : i∈allEast s 114 := by
      obtain ⟨hj,hdir,_⟩ := mem_phases.1 hi
      exact List.mem_filter.2 ⟨List.mem_range.2 hj,decide_eq_true hdir⟩
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact hv c hi
      · exact hv (c+1) hi
    · exact hv (c+2) hi
  have hle := hall.length_le_of_subset hsub
  have hclock := allEast_clock s 114
  have hx := congrArg Prod.fst (h 0 (Nat.le_refl _)).1
  have hp := (h 0 (Nat.le_refl _)).2
  simp only [Nat.zero_add,run_zero] at hx hp
  change (run s 114).pos.1=s.pos.1+3 at hx
  rw [hx,show phase (run s 114)=phase s by unfold phase; rw [hp]] at hclock
  simpa only [a,b,d,List.length_append] using (show (a++b++d).length≤30 by omega)

/-- Comparing the 34 and 38 clocks isolates exact counts on the
first possible period (114) at a positive three-column displacement. -/
theorem phase_east_at_114 {s : State} {y : Int}
    (h : HighwayFrom s 0 114 (3,y)) (hf : FiniteSupport s.board) (c : Int) :
    (cutPhases s 114 c true).length=10 := by
  obtain ⟨A,hA⟩ := far_nine_crossings Eight.ninth_transfer h hf
  obtain ⟨B,hB,hwhite⟩ := fresh_east_cut hf
  have hFar (z : Int) : ∃ X : Int, A≤X ∧ B≤X ∧ s.pos.1+118≤X ∧ X%3=z%3 := by
    let M := max (max A B) (s.pos.1+118)
    have h₁ : A≤M := by dsimp [M]; omega
    have h₂ : B≤M := by dsimp [M]; omega
    have h₃ : s.pos.1+118≤M := by dsimp [M]; omega
    refine ⟨M+(z-M)%3,by omega,by omega,by omega,by omega⟩
  have hCut (X : Int) (hX : s.pos.1+118≤X) :
      ∃ M : Nat, ∀ N≥M, (eastEntries X s N).length=(cutPhases s 114 X true).length := by
    obtain ⟨M,hM⟩ := cut_histogram (d:=true) (X:=X) h (by decide) (by
      intro i hi
      have hb := x_le_xstart_add_time s (i+1)
      change (run s (i+1)).pos.1≤X
      omega)
    exact ⟨M,fun N hn => by rw [east_is_times]; exact hM N hn⟩
  have hgrow (k : Nat) : (run s (114*k)).pos.1=s.pos.1+3*(k:Int) := by
    have hx (n : Nat) (_ : 0≤n) : (run s (n+114)).pos.1=(run s n).pos.1+3 :=
      congrArg Prod.fst (h n (Nat.zero_le _)).1
    simpa only [Nat.zero_add,Nat.add_zero,run_zero,Int.mul_comm] using x_period_blocks hx k 0
  have hfloor (z : Int) : 9≤(cutPhases s 114 z true).length := by
    obtain ⟨X,h₁,_,h₃,hres⟩ := hFar z
    obtain ⟨M,hM⟩ := hCut X h₃
    let k := M+(X+16-s.pos.1).toNat+1
    have hn : X+13≤(run s (114*k)).pos.1 := by rw [hgrow]; dsimp [k]; omega
    have h9 := hA X h₁ (114*k) hn
    rw [hM (114*k) (by dsimp [k]; omega)] at h9
    simpa only [cutPhases,hres] using h9
  have h10 (z : Int) : 10≤(cutPhases s 114 z true).length := by
    obtain ⟨X,h₁,h₂,h₃,hres⟩ := hFar z
    obtain ⟨M₀,hM₀⟩ := hCut X h₃
    obtain ⟨M₂,hM₂⟩ := hCut (X+2) (by omega)
    obtain ⟨M₃,hM₃⟩ := hCut (X+3) (by omega)
    let k := M₀+M₂+M₃+(X+16-s.pos.1).toNat+1
    have hn : X+11≤(run s (114*k)).pos.1 := by rw [hgrow]; dsimp [k]; omega
    have he := Nine.transfer (s:=s) (X:=X) (N:=114*k) (by omega)
      (fun p hp => hwhite p (by omega)) hn
    rw [hM₀ _ (by dsimp [k]; omega)] at he
    rcases he with he | he
    · simpa only [cutPhases,hres] using he
    · rw [hM₂ _ (by dsimp [k]; omega),hM₃ _ (by dsimp [k]; omega)] at he
      have hsame : cutPhases s 114 (X+3) true = cutPhases s 114 X true := by
        simp only [cutPhases,show (X+3)%3=X%3 by omega]
      rw [hsame] at he
      have hall := three_phase_budget h X
      have hl₀ := hfloor X
      have hl₁ := hfloor (X+1)
      have hl₂ := hfloor (X+2)
      have hh : 10≤(cutPhases s 114 X true).length := by omega
      simpa only [cutPhases,hres] using hh
  have hb := three_phase_budget h c
  have h₀ := h10 c
  have h₁ := h10 (c+1)
  have h₂ := h10 (c+2)
  omega

#print axioms phase_east_at_114

end LangtonsAnt.FreshPieces
