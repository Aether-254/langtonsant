import FourHistogram
import AxisTenTransfer

namespace LangtonsAnt.FreshPieces
open DiagonalStrip EastExcursionReplay

private def eastPhase (s : State) (i : Nat) : Bool := decide ((run s (i+1)).dir=.east)

private def eastPhaseCount (s : State) (P : Nat) : Nat := ((List.range P).filter (eastPhase s)).length

private theorem phase_step (s : State) :
    4 * (if (step s).dir=.east then (1:Int) else 0) + 2*s.pos.1 + phase s =
      1 + 2*(step s).pos.1 + phase (step s) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [phase,step,turn,hd,hc,Direction.horizontal,Direction.left,Direction.right,move] <;> omega

private theorem eastPhaseCount_telescope (s : State) (P : Nat) :
    4*(eastPhaseCount s P : Int) + 2*s.pos.1 + phase s =
      (P:Int)+2*(run s P).pos.1 + phase (run s P) := by
  induction P with
  | zero => simp [eastPhaseCount]
  | succ P ih =>
      have h := phase_step (run s P)
      simp only [eastPhaseCount,List.range_succ,List.filter_append,List.length_append] at ih ⊢
      have eq : (run s (P+1)) = step (run s P) := rfl
      simp only [eq] at *
      by_cases he : (step (run s P)).dir = .east
      · simp [eastPhase,he] at *
        omega
      · simp [eastPhase,he] at *
        omega

private theorem fourPart (L : List Nat) (p : Nat → Bool) (x : Nat → Int) :
    (L.filter (fun n => p n && decide (x n % 4 = 0))).length +
      (L.filter (fun n => p n && decide (x n % 4 = 1))).length +
      (L.filter (fun n => p n && decide (x n % 4 = 2))).length +
      (L.filter (fun n => p n && decide (x n % 4 = 3))).length = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons i l ih =>
    cases hp : p i
    · simp only [List.filter_cons,hp,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact ih
    · have hz : x i % 4 = 0 ∨ x i % 4 = 1 ∨ x i % 4 = 2 ∨ x i % 4 = 3 := by omega
      rcases hz with h|h|h|h <;> simp [hp,h] at * <;> omega

private theorem sum_east (s : State) (P : Nat) :
    (fourPhases s P 0 true).length + (fourPhases s P 1 true).length +
    (fourPhases s P 2 true).length + (fourPhases s P 3 true).length = eastPhaseCount s P := by
  have res (c : Int) (hc : c%4=c) :
      fourPhases s P c true =
        (List.range P).filter (fun n => eastPhase s n && decide (cutOf s n true % 4 = c)) := by
    unfold fourPhases
    apply List.filter_congr
    intro i _
    simp only [cutDir,↓reduceIte,hc,eastPhase]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [res 0 (by decide),res 1 (by decide),res 2 (by decide),res 3 (by decide)]
  exact fourPart (List.range P) (eastPhase s) (fun i => cutOf s i true)


open Tenth (credit₂ credit₅)

abbrev FourProfile := Nat × Nat × Nat × Nat

def allowed168 : List FourProfile :=
  [(7,17,11,9),(8,16,11,9),(9,9,15,11),(9,10,14,11),
    (10,10,13,11),(10,12,10,12),(10,12,11,11),(11,11,11,11)]

def posRot (a b c d : Nat) : Bool :=
  allowed168.contains (a,b,c,d) || allowed168.contains (b,c,d,a) ||
  allowed168.contains (c,d,a,b) || allowed168.contains (d,a,b,c)

def paid168 (a b c d : Nat) : Bool :=
  decide (11≤a+credit₂ c+credit₅ b) && decide (11≤b+credit₂ d+credit₅ c) &&
    decide (11≤c+credit₂ a+credit₅ d) && decide (11≤d+credit₂ b+credit₅ a)

set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
private theorem finite_profile :
    ((List.range 45).all fun a => (List.range (45-a)).all fun b =>
      (List.range (45-a-b)).all fun c =>
        let d := 44-a-b-c
        !paid168 a b c d || posRot a b c d) = true := by decide +kernel

theorem paid_roster_168 {a b c d : Nat} (hs : a+b+c+d=44)
    (ha : 11≤a+credit₂ c+credit₅ b) (hb : 11≤b+credit₂ d+credit₅ c)
    (hc : 11≤c+credit₂ a+credit₅ d) (hd : 11≤d+credit₂ b+credit₅ a) :
    posRot a b c d=true := by
  have h := List.all_eq_true.1 finite_profile a (List.mem_range.2 (by omega))
  have h := List.all_eq_true.1 h b (List.mem_range.2 (by omega))
  have h := List.all_eq_true.1 h c (List.mem_range.2 (by omega))
  simpa only [show 44-a-b-c=d by omega,paid168,decide_eq_true ha,decide_eq_true hb,
    decide_eq_true hc,decide_eq_true hd,Bool.and_self,Bool.not_true,Bool.false_or] using h

private theorem farTransfer168 (s : State) (hf : FiniteSupport s.board)
    {y : Int} (h : HighwayFrom s 0 168 (4,y)) (c : Int) :
    11 ≤ (fourPhases s 168 c true).length +
      credit₂ (fourPhases s 168 (c+2) true).length +
      credit₅ (fourPhases s 168 (c+1) true).length := by
  obtain ⟨A,_,hwhite⟩ := fresh_east_cut hf
  let L := max A (s.pos.1+169)
  let X := L+(c-L)%4
  have hres (j : Int) : (X+j)%4=(c+j)%4 := by dsimp [X]; omega
  have hLX : L≤X := by dsimp [X]; omega
  have hX (j : Int) (hj : 0≤j) (i : Nat) (hi : i<168) :
      cutOf s i true≤X+j := by
    have := x_le_xstart_add_time s (i+1)
    dsimp [cutOf,L] at *
    omega
  obtain ⟨Ma,hMa⟩ := four_cut_histogram (d:=true) (X:=X) h (by decide)
    (fun i hi => by simpa using hX 0 (by omega) i hi)
  obtain ⟨Mb,hMb⟩ := four_cut_histogram (d:=true) (X:=X+2) h (by decide) (hX 2 (by decide))
  obtain ⟨Mc,hMc⟩ := four_cut_histogram (d:=true) (X:=X+5) h (by decide) (hX 5 (by decide))
  have hperiod (n : Nat) (_ : 0≤n) : (run s (n+168)).pos.1=(run s n).pos.1+4 :=
    congrArg Prod.fst (h n (Nat.zero_le _)).1
  let k := Ma+Mb+Mc+(X+13-s.pos.1).toNat+1
  let N := 168*k
  have grow := x_period_blocks hperiod k 0
  simp only [Nat.zero_add,Nat.add_zero,run_zero] at grow
  have hN : X+13≤(run s N).pos.1 := by
    change X+13≤(run s (168*k)).pos.1
    rw [grow]
    dsimp only [k]
    omega
  have hh := Tenth.transfer (s:=s) (X:=X) (N:=N)
    (by dsimp [L] at hLX; omega) (fun p hp => hwhite p (by dsimp [L] at hLX; omega)) hN
  rw [east_is_times,east_is_times,east_is_times,
    hMa N (by dsimp [N,k]; omega),hMb N (by dsimp [N,k]; omega),hMc N (by dsimp [N,k]; omega)] at hh
  have eq (j : Int) : fourPhases s 168 (X+j) true=fourPhases s 168 (c+j) true := by
    simp only [fourPhases,hres]
  have h0 := eq 0
  simp only [Int.add_zero] at h0
  have h5 : fourPhases s 168 (X+5) true=fourPhases s 168 (c+1) true := by
    rw [eq 5]
    simp only [fourPhases,show (c+5)%4=(c+1)%4 by omega]
  rwa [h0,eq 2,h5] at hh

theorem phase_roster_168 (s : State) (hf : FiniteSupport s.board) {y : Int}
    (h : HighwayFrom s 0 168 (4,y)) :
    posRot (fourPhases s 168 0 true).length (fourPhases s 168 1 true).length
      (fourPhases s 168 2 true).length (fourPhases s 168 3 true).length=true := by
  have hs := eastPhaseCount_telescope s 168
  have hx : (run s 168).pos.1=s.pos.1+4 := congrArg Prod.fst (h 0 (by omega)).1
  have hd : (run s 168).dir=s.dir := (h 0 (by omega)).2
  have hp : phase (run s 168)=phase s := by unfold phase; rw [hd]
  rw [hx,hp] at hs
  have he := sum_east s 168
  have ha := farTransfer168 s hf h 0
  have hb := farTransfer168 s hf h 1
  have hc := farTransfer168 s hf h 2
  have hd' := farTransfer168 s hf h 3
  have red (i j : Int) (hr : i%4 = j%4) : fourPhases s 168 i true=fourPhases s 168 j true := by
    simp only [fourPhases,hr]
  rw [red (0+2) 2 (by decide),red (0+1) 1 (by decide)] at ha
  rw [red (1+2) 3 (by decide),red (1+1) 2 (by decide)] at hb
  rw [red (2+2) 0 (by decide),red (2+1) 3 (by decide)] at hc
  rw [red (3+2) 1 (by decide),red (3+1) 0 (by decide)] at hd'
  exact paid_roster_168 (by omega) ha hb hc hd'

#print axioms paid_roster_168
#print axioms phase_roster_168
end LangtonsAnt.FreshPieces
