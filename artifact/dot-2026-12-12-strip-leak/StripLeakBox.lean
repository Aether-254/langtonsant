import StripLeakLayer

/-!
# A five-column core in any rectangle

The width outside the core is split into two boundary layers. Their
thicknesses are independent parameters: balancing them gives the
smallest exponent in the tall-rectangle bound.
-/

namespace LangtonsAnt.StripFive.Leak
open StripRow (view view_step view_run)
open AxialCurrent (Box)

def allowance (H L R : Nat) : Nat :=
  H * (shell ((H+1)/2) L + shell ((H+1)/2) R)

def limit (W H : Nat) : Nat :=
  24*(H*H/4) + 4*H + 22*((H-1)*allowance H ((W-5)/2) ((W-4)/2)) - 2

variable {X B : Int} {s : State} {n W H L R : Nat}

theorem exterior_split (X : Int) (s : State) (n : Nat) :
    outside X s n = left X s n + left (-X-4) (view false false s) n := by
  unfold outside left
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [debit,times_succ,times_succ,view_step,ih]
    have hx : (view false false s).pos.1= -s.pos.1 := rfl
    simp only [hx,decide_eq_true_eq,true_and]
    by_cases h : inside X s.pos.1 <;> simp only [h,not_true_eq_false,not_false_eq_true,↓reduceIte]
      <;> unfold inside at h <;> split <;> split <;> omega

theorem exterior (hb : Box s n X B W H) (hw : W=L+5+R) :
    outside (X+L) s n ≤ allowance H L R := by
  have hl : Wall s n X B H :=
    ⟨fun i hi => ⟨(hb i hi).1,(hb i hi).2.2⟩⟩
  have hr : Wall (view false false s) n (1-X-W) B H := by
    constructor
    intro i hi
    have := hb i hi
    rw [view_run]
    change 1-X-(W:Int) ≤ -(run s i).pos.1 ∧
      B ≤ (run s i).pos.2 ∧ (run s i).pos.2<B+H
    omega
  rw [exterior_split,show -(X+(L:Int))-4=1-X-W+R by omega,allowance,Nat.mul_add]
  exact Nat.add_le_add (hl.layer L) (hr.layer R)

theorem asymmetric (hb : Box s n X B W H) (hH : 0<H) (hw : W=L+5+R) :
    n+2 ≤ 24*(H*H/4) + 4*H + 22*((H-1)*allowance H L R) := by
  have h := robust (X+L) hH (B:=B) (s:=s) (n:=n) (fun i hi => (hb i hi).2.2)
  have ht : Box s (n-1) X B W H := fun i hi => hb i (by omega)
  have := Nat.mul_le_mul_left (H-1) (exterior ht hw)
  omega

theorem balanced (hb : Box s n X B W H) (hH : 0<H) (hW : 5≤W) :
    n+2 ≤ 24*(H*H/4) + 4*H +
      22*((H-1)*allowance H ((W-5)/2) ((W-4)/2)) :=
  asymmetric hb hH (by omega)

theorem duration (hb : Box s n X B W H) (hW : 5≤W) : n≤limit W H := by
  by_cases hn : 0<n
  · have hH : 0<H := by have := hb 0 hn; omega
    have := balanced hb hH hW
    unfold limit
    omega
  omega

theorem escape (s : State) (T W H : Nat) (X B : Int) (hW : 5≤W) :
    ∃ j ≤ limit W H, (run s (T+j)).pos.1<X ∨ X+W≤(run s (T+j)).pos.1 ∨
      (run s (T+j)).pos.2<B ∨ B+H≤(run s (T+j)).pos.2 := by
  apply Classical.byContradiction
  intro hn
  have hb : Box (run s T) (limit W H+1) X B W H := by
    intro i hi
    rw [←run_add]
    have h : ¬ ((run s (T+i)).pos.1<X ∨ X+W≤(run s (T+i)).pos.1 ∨
        (run s (T+i)).pos.2<B ∨ B+H≤(run s (T+i)).pos.2) :=
      fun he => hn ⟨i,by omega,he⟩
    omega
  exact Nat.not_succ_le_self _ (duration hb hW)

end LangtonsAnt.StripFive.Leak
