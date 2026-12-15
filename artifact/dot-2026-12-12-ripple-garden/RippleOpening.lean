import RippleStairs

/-! The short transient before the repeating first-visit schedule. -/
namespace LangtonsAnt.Ripple.Garden

def firsts : List Nat := [0,1,2,3,4,7,12,13,14,15,16,19,24,25,26,29,30,31,39,40,41,44,45,46,49,50,58,67,68,69,70,71,85]

def early (m : Nat) : Nat := [0,2,3,4,13,16,24,25,26,29,30,31,39,40,41,44,58,69][m]?.getD 0

def budget (n : Nat) :=
  let qs := firsts.filter (fun i => decide (i<n))
  let a := (qs.filter (fun i => coded (8+i))).length
  max a (qs.length-a)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem opening_ok : (scan 86 0 (0,0) .north []).hits=firsts := by decide +kernel

theorem firsts_ok : arrivals 86 0=firsts :=
  (congrArg Snapshot.hits (scan_start 86 0 stem_pos stem_dir (L:=[]) rfl)).symm.trans opening_ok

theorem early_ok :
    (List.range 18).all (fun m =>
      let q := early m
      decide (q<86 ∧ budget q≤m ∧ m<budget (q+1) ∧ 52*m≤11*(q+3)+315))=true :=
  by decide +kernel

theorem not_heel {i : Nat} (hi : i<86) : wordPos w i ≠ heel := by
  intro he
  have h : heel∈roll w 86 := mem_roll.mpr ⟨i,hi,he⟩
  rw [init_state.2.2] at h
  exact (show heel∉initial by decide) h

theorem invoice_open {i : Nat} (hi : i<86) :
    bill w (i+1) = bill w i+
      if novel i && coded (8+i) then 1 else 0 := by
  have he : coded (8+i)=w i := (code_eq _).trans (stem_read i).symm
  rw [bill,bill,invoice,he]
  by_cases h : wordPos w i ∈ roll w i
  · simp [h,novel]
  · cases w i <;> simp [price,h,novel,not_heel hi]

theorem invoices {n i : Nat} (hi : i+n≤86) :
    bill w (i+n)=bill w i+
      ((arrivals n i).filter fun j => coded (8+j)).length := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show i+n.succ=i+1+n by omega,ih (by omega),invoice_open (by omega),arrivals]
    cases novel i <;> cases he : coded (8+i) <;> simp [he] <;> omega

def demand (n : Nat) := max (bill w n) (other n)

theorem budget_eq {n : Nat} (hn : n≤86) : budget n=demand n := by
  have hh : firsts.filter (fun i => decide (i<n))=arrivals n 0 := by
    have h := arrivals_trim 0 hn
    simpa only [firsts_ok,Nat.zero_add] using h
  have hi := invoices (n:=n) (i:=0) (by omega)
  have hl := count_hits n 0
  rw [Nat.zero_add,show bill w 0=0 from rfl,Nat.zero_add] at hi
  rw [Nat.zero_add,show (roll w 0).length=0 from rfl,Nat.zero_add] at hl
  have hs := split_bill (opposite_guess (signal planted) (key planted)) n
  rw [planted_correct,hl] at hs
  change bill w n+other n=_ at hs
  rw [budget,demand]
  simp only [hh,←hi,←hs,Nat.add_sub_cancel_left]

end LangtonsAnt.Ripple.Garden
