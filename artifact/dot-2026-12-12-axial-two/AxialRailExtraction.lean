import AxialRails
import TwoCellAxial

/-!
# Extracting the timed axial interface

For P = 8m+4 and translation (2,0), attach time
  (phase - (4m+2) x + phase%2) / 4
to each visit. The correction treats a horizontal arrival as occurring
at the end of its outgoing vertical step. The division is exact, even
across the period seam. In each class this orders phases exactly as the
stable ranks do.
-/

namespace LangtonsAnt.AxialRails
open TwoCellAxial

def raw (m : Int) (w : Nat → Bool) (i : Nat) : Int :=
  (i:Int) - (4*m+2) * (wordPos w i).1 + (i%2:Nat)

def stamp (m : Int) (w : Nat → Bool) (i : Nat) : Int := raw m w i / 4

def delay (m : Int) : Direction → Int
  | .east => -m
  | .west => m+1
  | _ => 0

variable {m : Int} {P : Nat} {w : Nat → Bool}

theorem raw_next (m : Int) (w : Nat → Bool) (i : Nat) :
    raw m w (i+1) = raw m w i + 4*delay m (Drift.outDir w i) := by
  have hp : wordPos w (i+1) = move (wordPos w i) (Drift.outDir w i) := rfl
  unfold raw
  rw [hp]
  by_cases he : i%2 = 0
  · rcases outDir_horizontal_of_even w he with h|h <;>
      simp only [h,delay,move,Int.mul_add,Int.mul_sub,Int.mul_one] <;> omega
  · rcases outDir_vertical_of_odd (i := i) w (by omega) with h|h <;>
      simp only [h,delay,move] <;> omega

theorem stamp_exact (m : Int) (w : Nat → Bool) (i : Nat) :
    raw m w i = 4*stamp m w i := by
  induction i with
  | zero => simp [stamp,raw,wordPos,wordTrace]
  | succ i ih =>
    unfold stamp at *
    rw [raw_next]
    omega

theorem stamp_step (hd : wordDrift P w = (2,0)) (hm : (P:Int) = 8*m+4)
    {i : Nat} (hi : i < P) :
    stamp m w (Drift.succ P i) = stamp m w i + delay m (Drift.outDir w i) := by
  have he : raw m w (Drift.succ P i) = raw m w (i+1) := by
    unfold Drift.succ UnitDiagonalMatching.succ
    by_cases hh : i+1 < P
    · rw [Nat.mod_eq_of_lt hh]
    have hp : wordPos w P = (2,0) := hd
    rw [show i+1=P by omega,Nat.mod_self]
    simp only [raw,hp,show wordPos w 0 = (0,0) by rfl]
    omega
  rw [raw_next,stamp_exact,stamp_exact] at he
  omega

private theorem raw_stable (hm : (P:Int) = 8*m+4) (w : Nat → Bool) (i : Nat) :
    raw m w i = Drift.stableTime (2,0) P w i + (i%2:Nat) -
      (4*m+2)*((wordPos w i).1%2) := by
  simp only [raw,Drift.stableTime,Drift.lift,show ¬ (2:Int)=0 by decide,↓reduceIte]
  let x := (wordPos w i).1
  have he : (4*m+2)*x = (P:Int)*(x/2) + (4*m+2)*(x%2) := by
    calc
      _ = (4*m+2) * (x/2*2+x%2) := by rw [Int.ediv_mul_add_emod]
      _ = _ := by
        rw [Int.mul_add,Int.mul_comm (x/2) 2,← Int.mul_assoc,show (4*m+2)*2=(P:Int) by omega]
  unfold x at he
  omega

private theorem stamp_order (hd : wordDrift P w = (2,0)) (hm : (P:Int) = 8*m+4)
    (c : Point) :
    ((rankList (2,0) c P w).map (stamp m w)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (rankList_pairwise_lt hd drift_two_zero_ne_zero)
  intro i j hi hj h
  obtain ⟨hi',hi''⟩ := Drift.mem_classPhases.mp ((mem_rankList hd drift_two_zero_ne_zero).mp hi)
  obtain ⟨hj',hj''⟩ := Drift.mem_classPhases.mp ((mem_rankList hd drift_two_zero_ne_zero).mp hj)
  have hc : Drift.SameClass (2,0) (wordPos w i) (wordPos w j) := hi''.trans hj''.symm
  have ht := (Drift.stableRank_lt_iff_stableTime_lt hd drift_two_zero_ne_zero hi' hj' hc).mp h
  have hp := (sameClass_two_zero_iff _ _).mp hc
  have hp' : i%2 = j%2 := by
    have := wordPos_sum_parity w i
    have := wordPos_sum_parity w j
    omega
  have ha := raw_stable hm w i
  have hb := raw_stable hm w j
  rw [hp',hp.2,stamp_exact] at ha
  rw [stamp_exact] at hb
  omega

def vertical (m : Int) (P : Nat) (w : Nat → Bool) (y : Int) : Events :=
  (QList P w y).map (fun i => (stamp m w i,inPos w i))

def horizontal (m : Int) (P : Nat) (w : Nat → Bool) (y : Int) : Events :=
  (CList P w y).map (fun i => (stamp m w i,!outPos w i))

def cut (m : Int) (P : Nat) (w : Nat → Bool) (y : Int) : Boundary :=
  ⟨port (vertical m P w y) false,port (horizontal m P w y) false⟩

private theorem alternate_rank (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (c : Point) (f : Nat → Bool) (m : Int) :
    alternate ((rankList (2,0) c P w).map (fun i => (stamp m w i,f i))) =
      (rankList (2,0) c P w).map (fun i => (stamp m w i,f i ^^ w i)) := by
  unfold alternate
  rw [List.length_map,rankList_length,← rankList_map_stableRank hd drift_two_zero_ne_zero,
    List.zip_map',List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hi',_⟩ := Drift.mem_classPhases.mp ((mem_rankList hd drift_two_zero_ne_zero).mp hi)
  simp only [Function.comp_apply,Drift.consistentWord_stableRank_color h hi']

private theorem port_of_tag {l : List Nat} {tag target : Nat → Bool} {b : Bool}
    (m : Int) (w : Nat → Bool)
    (he : ∀ i ∈ l, (tag i == b) = target i) :
    port (l.map (fun i => (stamp m w i,tag i))) b =
      (l.filter target).map (stamp m w) := by
  rw [port,List.filter_map,List.map_map]
  exact congrArg (List.map (stamp m w)) (List.filter_congr he)

private theorem along {d : Direction} {c₁ c₂ : Point}
    (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) (hc : Drift.SameClass (2,0) (move c₁ d) c₂) :
    (((rankList (2,0) c₁ P w).filter (fun i => decide (Drift.outDir w i = d))).map
      (stamp m w)).map (fun t => t + delay m d) =
      ((rankList (2,0) c₂ P w).filter (fun i => decide (Drift.inDir w i = d))).map
        (stamp m w) := by
  rw [← rankList_filter_outDir_map_succ h.1 hd hc,List.map_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hi',he⟩ := List.mem_filter.mp hi
  obtain ⟨hi'',_⟩ := Drift.mem_classPhases.mp ((mem_rankList hd drift_two_zero_ne_zero).mp hi')
  simp only [Function.comp_apply,stamp_step hd hm hi'',of_decide_eq_true he]

private theorem q_port (hd : wordDrift P w = (2,0)) (m y : Int) (b : Bool) :
    port (vertical m P w y) b =
      ((QList P w y).filter (fun i => decide
        (Drift.inDir w i = if b then .north else .south))).map (stamp m w) := by
  apply port_of_tag
  intro i hi
  rw [inPos_QList hd hi]
  rcases (QList_dirs hd hi).1 with he|he <;> cases b <;> rw [he] <;> rfl

private theorem c_port (hd : wordDrift P w = (2,0)) (m y : Int) (b : Bool) :
    port (horizontal m P w y) b =
      ((CList P w y).filter (fun i => decide
        (Drift.outDir w i = if b then .south else .north))).map (stamp m w) := by
  apply port_of_tag
  intro i hi
  rw [outPos_CList hd hi]
  rcases (CList_dirs hd hi).2 with he|he <;> cases b <;> rw [he] <;> rfl

private theorem h_port (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (m y : Int) (b : Bool) :
    port (alternate (vertical m P w y)) b =
      ((QList P w y).filter (fun i => decide
        (Drift.outDir w i = if b then .east else .west))).map (stamp m w) := by
  rw [vertical,QList,alternate_rank h hd]
  apply port_of_tag
  intro i hi
  rw [QList_left_iff_xor (y := y) hd hi,outPos_QList (y := y) hd hi]
  rcases (QList_dirs (y := y) hd hi).2 with he|he <;> rw [he] <;>
    cases inPos w i <;> cases b <;> rfl

private theorem v_port (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (m y : Int) (b : Bool) :
    port (alternate (horizontal m P w y)) b =
      ((CList P w y).filter (fun i => decide
        (Drift.inDir w i = if b then .east else .west))).map (stamp m w) := by
  rw [horizontal,CList,alternate_rank h hd]
  apply port_of_tag
  intro i hi
  rw [CList_left_iff_not_xor (y := y) hd hi,inPos_CList (y := y) hd hi]
  rcases (CList_dirs (y := y) hd hi).1 with he|he <;> rw [he] <;>
    cases outPos w i <;> cases b <;> rfl

theorem fits (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) (y : Int) :
    Fits m true (cut m P w (y-1)) (cut m P w y)
      (vertical m P w y) (horizontal m P w y) := by
  constructor
  · rw [vertical,List.map_map]
    exact stamp_order hd hm _
  · rw [horizontal,List.map_map]
    exact stamp_order hd hm _
  · rw [cut,q_port hd,c_port hd]
    have ht := along h hd hm (sameClass_move_cRep_north (y-1))
    rw [show y-1+1=y by omega] at ht
    simp only [delay,Int.add_zero,List.map_map,Function.comp_def] at ht
    exact ht.symm
  · rw [cut,q_port hd,c_port hd]
    have ht := along h hd hm (sameClass_move_cRep_south y)
    simp only [delay,Int.add_zero,List.map_map,Function.comp_def] at ht
    exact ht
  · rfl
  · rfl
  · intro d
    rw [h_port h hd,v_port h hd]
    cases d with
    | false => exact along h hd hm (sameClass_move_qRep_west y)
    | true => exact along h hd hm (sameClass_move_qRep_east y)

theorem cut_size (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (m y : Int) : (cut m P w y).size = nCnt P w y := by
  change (port (vertical m P w y) false).length = _
  rw [q_port hd,List.length_map,← sCnt_succ_eq_nCnt h.1 hd,
    sCnt_eq_arr_south h.1 hd,show y+1-1=y by omega]
  exact ((rankList_perm_classPhases (c := qRep y) hd drift_two_zero_ne_zero).filter
    (fun i => decide (Drift.inDir w i = .south))).length_eq

theorem cut_balance (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (m y : Int) : (cut m P w y).leave.length = (cut m P w y).size := by
  rw [cut_size h hd]
  change (port (horizontal m P w y) false).length = _
  rw [c_port hd,List.length_map]
  exact ((rankList_perm_classPhases (c := cRep y) hd drift_two_zero_ne_zero).filter
    (fun i => decide (Drift.outDir w i = .north))).length_eq

theorem cut_zero (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (m y : Int) (hz : nCnt P w y = 0) : cut m P w y = blank := by
  have h₁ := cut_size h hd m y
  have h₂ := cut_balance h hd m y
  rw [h₁,hz] at h₂
  rw [hz] at h₁
  cases he : cut m P w y with
  | mk a b =>
    rw [he] at h₁ h₂
    have e₁ : a = [] := List.length_eq_zero_iff.mp h₁
    have e₂ : b = [] := List.length_eq_zero_iff.mp h₂
    rw [e₁,e₂]
    rfl

def traffic (P : Nat) (w : Nat → Bool) (y : Int) (fwd : Bool) : Nat → Nat
  | 0 => 0
  | n+1 =>
    if fwd then nCnt P w y + traffic P w (y+1) fwd n
    else nCnt P w (y-1) + traffic P w (y-1) fwd n

theorem chain_from_bottom (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) {y : Int} {n : Nat}
    (hp : ∀ j, y ≤ j → j < y+n → 0 < nCnt P w j) :
    Chain m true (cut m P w (y-1)) n (traffic P w y true n) := by
  induction n generalizing y with
  | zero => exact .done
  | succ n ih =>
    have hr := ih (y := y+1) (fun j h₁ h₂ => hp j (by omega) (by omega))
    rw [show y+1-1=y by omega] at hr
    have ht := Chain.more (fits h hd hm y)
      (by rw [cut_size h hd]; exact hp y (by omega) (by omega))
      (cut_balance h hd m y) hr
    rw [cut_size h hd] at ht
    exact ht

theorem chain_from_top (h : ConsistentWord P w) (hd : wordDrift P w = (2,0))
    (hm : (P:Int) = 8*m+4) {y : Int} {n : Nat}
    (hp : ∀ j, y-n ≤ j → j < y → 0 < nCnt P w j) :
    Chain m false (cut m P w y).swap n (traffic P w y false n) := by
  induction n generalizing y with
  | zero => exact .done
  | succ n ih =>
    have hr := ih (y := y-1) (fun j h₁ h₂ => hp j (by omega) (by omega))
    have hs : (cut m P w (y-1)).swap.size = nCnt P w (y-1) :=
      (cut_balance h hd m _).trans (cut_size h hd _ _)
    have ht := Chain.more (fits h hd hm y).reverse
      (by rw [hs]; exact hp _ (by omega) (by omega))
      (by rw [hs]; exact cut_size h hd m (y-1)) hr
    rw [hs] at ht
    exact ht

end LangtonsAnt.AxialRails
