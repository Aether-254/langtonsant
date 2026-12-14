import FoldVisits

/-!
# The finite construction part of the chronological list

The auxiliary past consists only of the completed runs used to
prepare the seed board. It contributes nothing at cuts beyond its
P-step range. At x=0 it contributes every launch height except
the last, in the original order.
-/

namespace LangtonsAnt.FreshPieces.Fold

def duration : Nat → State → Nat
  | 0,_ => 0
  | n+1,s => if s.pos.1<0 then 0 else duration n (step s)+1

def past (P : Nat) (X : Int) : State → List Int → List Int
  | _,[] => []
  | s,y::ys => visits s X (duration P s) ++
      past P X (launch (returned P s).board y) ys

variable {s : State} {B : Board} {n t P : Nat} {X Y : Int} {v : Point}
  {ys : List Int}

private theorem step_run (s : State) (n : Nat) : run (step s) n=run s (n+1) := by
  have h : step s=run s 1 := rfl
  rw [h,←run_add,Nat.add_comm]

theorem duration_valid (n : Nat) (s : State) :
    duration n s≤n ∧ returned n s=run s (duration n s) ∧
      ∀ j, j<duration n s → 0≤(run s j).pos.1 := by
  induction n generalizing s with
  | zero => exact ⟨Nat.le_refl _,rfl,by rw [duration];omega⟩
  | succ n ih =>
    rw [duration,returned]
    by_cases hx : s.pos.1<0
    · rw [ite_eq_left hx,ite_eq_left hx]
      exact ⟨Nat.zero_le _,rfl,by omega⟩
    obtain ⟨ht,he,hj⟩ := ih (step s)
    rw [ite_eq_right hx,ite_eq_right hx,he,step_run]
    refine ⟨by omega,rfl,?_⟩
    rintro (_|j) hj'
    · exact Int.le_of_not_gt hx
    rw [←step_run]
    exact hj j (by omega)

theorem duration_at (hl : t≤P) (hx : (run s t).pos.1<0)
    (hp : ∀ j, j<t → 0≤(run s j).pos.1) : duration P s=t := by
  obtain ⟨_,he,hh⟩ := duration_valid P s
  rw [returned_at hl hx hp] at he
  by_cases ht : t<duration P s
  · exact (Int.not_lt_of_ge (hh t ht) hx).elim
  by_cases ht' : duration P s<t
  · have h := hp _ ht'
    rw [←he] at h
    omega
  omega

theorem past_zero (hp : 0<P) (B : Board) (y : Int) (ys : List Int) :
    past P 0 (launch B y) ys ++ [(rebuild P (launch B y) ys).pos.2] = y::ys := by
  induction ys generalizing B y with
  | nil => rfl
  | cons z ys ih =>
    have hn : 0<duration P (launch B y) := by
      cases P with
      | zero => omega
      | succ n =>
        rw [duration,ite_eq_right (show ¬(launch B y).pos.1<0 from Int.not_lt_of_ge (Int.le_refl _))]
        omega
    have he := visits_zero (s:=launch B y) rfl rfl hn (duration_valid P _).2.2
    rw [past,rebuild,he,List.append_assoc,ih]
    rfl

theorem past_off (hx : (P:Int)≤X) (B : Board) (y : Int) (ys : List Int) :
    past P X (launch B y) ys=[] := by
  induction ys generalizing B y with
  | nil => rfl
  | cons z ys ih =>
    have hu := (duration_valid P (launch B y)).1
    have hv : (launch B y).pos.1+(duration P (launch B y):Int)≤X := by
      change 0+(duration P (launch B y):Int)≤X
      omega
    rw [past,visits_off hv,ih];rfl

theorem visits_pair (hx : 0≤(run s t).pos.1 ∧ (run s t).pos.1<v.1)
    (hd : (run s t).dir.horizontal=true) (hy : 0≤Y) :
    visits s (Y+v.1) (t+2)=visits s (Y+v.1) t := by
  have hx' := same_column hd
  rw [visits,stamp_off (by omega),List.append_nil,visits,stamp_off (by omega),List.append_nil]

#print axioms duration_at
#print axioms past_zero
#print axioms past_off

end LangtonsAnt.FreshPieces.Fold
