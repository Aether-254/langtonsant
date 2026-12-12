import PeriodCutHistogram
import AxisTenTransfer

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

/-- Total number of east-headed phases in the three congruence classes. -/
theorem four_mul_phase_mass {s : State} {P : Nat} {y : Int}
    (h : HighwayFrom s 0 P (3,y)) (c : Int) :
    4*((cutPhases s P c true).length + (cutPhases s P (c+1) true).length +
      (cutPhases s P (c+2) true).length) = P+6 := by
  let a := cutPhases s P c true
  let b := cutPhases s P (c+1) true
  let d := cutPhases s P (c+2) true
  have hnd (z : Int) : (cutPhases s P z true).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  have hd (x y : Int) (hne : x%3≠y%3) (i : Nat) (hi : i∈cutPhases s P x true)
      (j : Nat) (hj : j∈cutPhases s P y true) : i≠j := by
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
  have hsub : a++b++d⊆allEast s P := by
    intro i hi
    have hv (z : Int) (hi : i∈cutPhases s P z true) : i∈allEast s P := by
      obtain ⟨hj,hdir,_⟩ := mem_phases.1 hi
      exact List.mem_filter.2 ⟨List.mem_range.2 hj,decide_eq_true hdir⟩
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · exact hv c hi
      · exact hv (c+1) hi
    · exact hv (c+2) hi
  have hle := hall.length_le_of_subset hsub
  have hall' : (allEast s P).Nodup := List.filter_sublist.nodup List.nodup_range
  have hback : allEast s P ⊆ a++b++d := by
    intro i hi
    obtain ⟨hl,hh⟩ := List.mem_filter.mp hi
    have hlt := List.mem_range.mp hl
    have hdir : (run s (i+1)).dir=cutDir true := of_decide_eq_true hh
    have hc : cutOf s i true%3=c%3 ∨ cutOf s i true%3=(c+1)%3 ∨
        cutOf s i true%3=(c+2)%3 := by omega
    rcases hc with h₀|h₁|h₂
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (mem_phases.mpr ⟨hlt,hdir,h₀⟩))))
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (mem_phases.mpr ⟨hlt,hdir,h₁⟩))))
    · exact List.mem_append.mpr (.inr (mem_phases.mpr ⟨hlt,hdir,h₂⟩))
  have hge := hall'.length_le_of_subset hback
  have hclock := allEast_clock s P
  have hx := congrArg Prod.fst (h 0 (Nat.le_refl _)).1
  have hp := (h 0 (Nat.le_refl _)).2
  simp only [Nat.zero_add,run_zero] at hx hp
  change (run s P).pos.1=s.pos.1+3 at hx
  rw [hx,show phase (run s P)=phase s by unfold phase; rw [hp]] at hclock
  simpa only [a,b,d,List.length_append] using (show 4*(a++b++d).length=P+6 by omega)

def Oriented126 (a b c : Nat) : Prop :=
  ∃ d : Nat, d ≤ 2 ∧ a+d=11 ∧ b=11 ∧ c=11+d

def Profile126 (a b c : Nat) : Prop :=
  Oriented126 a b c ∨ Oriented126 b c a ∨ Oriented126 c a b

private theorem cyclic_budget {a b c : Nat}
    (ha : 9≤a) (hb : 9≤b) (hc : 9≤c) (ht : a+b+c≤33)
    (hta : 11≤a ∨ 22≤a+c) (htb : 11≤b ∨ 22≤b+a)
    (htc : 11≤c ∨ 22≤c+b) : Profile126 a b c := by
  by_cases h₀ : a<11
  · left; exact ⟨11-a,by omega,by omega,by omega,by omega⟩
  by_cases h₁ : b<11
  · right; left; exact ⟨11-b,by omega,by omega,by omega,by omega⟩
  right; right; exact ⟨11-c,by omega,by omega,by omega,by omega⟩

/-- At the first possible three-column period under the 42-clock, the
phase counts are a cyclic rotation of (11-d, 11, 11+d), d=0,1,2.
In particular equality of the three counts is not inferred from the
transfer alone. -/
theorem phase_east_at_126 {s : State} {y : Int}
    (h : HighwayFrom s 0 126 (3,y)) (hf : FiniteSupport s.board) (c : Int) :
    Profile126 (cutPhases s 126 c true).length (cutPhases s 126 (c+1) true).length
      (cutPhases s 126 (c+2) true).length := by
  obtain ⟨A,hA⟩ := far_nine_crossings Eight.ninth_transfer h hf
  obtain ⟨B,hB,hwhite⟩ := fresh_east_cut hf
  have hFar (z : Int) : ∃ X : Int, A≤X ∧ B≤X ∧ s.pos.1+130≤X ∧ X%3=z%3 := by
    let M := max (max A B) (s.pos.1+130)
    have h₁ : A≤M := by dsimp [M]; omega
    have h₂ : B≤M := by dsimp [M]; omega
    have h₃ : s.pos.1+130≤M := by dsimp [M]; omega
    refine ⟨M+(z-M)%3,by omega,by omega,by omega,by omega⟩
  have hCut (X : Int) (hX : s.pos.1+130≤X) :
      ∃ M : Nat, ∀ N≥M, (eastEntries X s N).length=(cutPhases s 126 X true).length := by
    obtain ⟨M,hM⟩ := cut_histogram (d:=true) (X:=X) h (by decide) (by
      intro i hi
      have hb := x_le_xstart_add_time s (i+1)
      change (run s (i+1)).pos.1≤X
      omega)
    exact ⟨M,fun N hn => by rw [east_is_times]; exact hM N hn⟩
  have hgrow (k : Nat) : (run s (126*k)).pos.1=s.pos.1+3*(k:Int) := by
    have hx (n : Nat) (_ : 0≤n) : (run s (n+126)).pos.1=(run s n).pos.1+3 :=
      congrArg Prod.fst (h n (Nat.zero_le _)).1
    simpa only [Nat.zero_add,Nat.add_zero,run_zero,Int.mul_comm] using x_period_blocks hx k 0
  have hfloor (z : Int) : 9≤(cutPhases s 126 z true).length := by
    obtain ⟨X,h₁,_,h₃,hres⟩ := hFar z
    obtain ⟨M,hM⟩ := hCut X h₃
    let k := M+(X+16-s.pos.1).toNat+1
    have hn : X+13≤(run s (126*k)).pos.1 := by rw [hgrow]; dsimp [k]; omega
    have h9 := hA X h₁ (126*k) hn
    rw [hM (126*k) (by dsimp [k]; omega)] at h9
    simpa only [cutPhases,hres] using h9
  have charge (z : Int) :
      11≤(cutPhases s 126 z true).length ∨
      22≤(cutPhases s 126 z true).length+(cutPhases s 126 (z+2) true).length := by
    obtain ⟨X,_,h₂,h₃,hres⟩ := hFar z
    obtain ⟨M₀,hM₀⟩ := hCut X h₃
    obtain ⟨M₂,hM₂⟩ := hCut (X+2) (by omega)
    obtain ⟨M₅,hM₅⟩ := hCut (X+5) (by omega)
    let k := M₀+M₂+M₅+(X+16-s.pos.1).toNat+1
    have hn : X+13≤(run s (126*k)).pos.1 := by rw [hgrow]; dsimp [k]; omega
    have he := Tenth.transfer (s:=s) (X:=X) (N:=126*k) (by omega)
      (fun p hp => hwhite p (by omega)) hn
    have hX : cutPhases s 126 X true = cutPhases s 126 z true := by
      simp only [cutPhases,hres]
    have hX₂ : cutPhases s 126 (X+2) true = cutPhases s 126 (z+2) true := by
      simp only [cutPhases,show (X+2)%3=(z+2)%3 by omega]
    have hX₅ : cutPhases s 126 (X+5) true = cutPhases s 126 (z+2) true := by
      simp only [cutPhases,show (X+5)%3=(z+2)%3 by omega]
    rw [hM₀ _ (by dsimp [k]; omega),hM₂ _ (by dsimp [k]; omega),
      hM₅ _ (by dsimp [k]; omega),hX,hX₂,hX₅] at he
    have := Tenth.disjoint_credit (cutPhases s 126 (z+2) true).length
    omega
  apply cyclic_budget (hfloor c) (hfloor (c+1)) (hfloor (c+2)) (by
    have := four_mul_phase_mass h c
    omega) (charge c)
  · simpa only [cutPhases,show (c+1+2)%3=c%3 by omega] using charge (c+1)
  · simpa only [cutPhases,show (c+2+2)%3=(c+1)%3 by omega] using charge (c+2)

theorem Profile126.budget {a b c : Nat} (h : Profile126 a b c) :
    a+b+c=33 ∧ 9≤a ∧ a≤13 ∧ (a=11 ∨ b=11 ∨ c=11) := by
  rcases h with ⟨d,hd,h₁,h₂,h₃⟩|⟨d,hd,h₁,h₂,h₃⟩|⟨d,hd,h₁,h₂,h₃⟩ <;> omega

#print axioms four_mul_phase_mass
#print axioms phase_east_at_126
#print axioms Profile126.budget
end LangtonsAnt.FreshPieces
