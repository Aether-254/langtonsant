import FoldRaceCheck

/-!
# First matching index in a bounded scan

A single tail-recursive comparison handles both post-race tasks:
finding the first entry into the eventual cycle (both lists move)
and finding the first positive return (one list stays fixed).
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

def march (B : Nat) : Nat → List Int → List Int
  | 0,l => l
  | k+1,l => march B k (observe B l).mark

def moveLeft (B : Nat) (fixed : Bool) (l : List Int) :=
  if fixed then l else (observe B l).mark

def align (B : Nat) (fixed : Bool) : Nat → Nat → List Int → List Int → Nat
  | 0,i,_,_ => i
  | c+1,i,l,r =>
    if l=r then i else align B fixed c (i+1) (moveLeft B fixed l) (observe B r).mark

def lead (B : Nat) (l : List Int) (k : Nat) :=
  align B false k 0 l (march B k l)

def lap (B : Nat) (l : List Int) (k : Nat) :=
  align B true (k-1) 1 l (observe B l).mark

variable {B k : Nat} {l : List Int}

theorem march_eq (B k : Nat) (l : List Int) : march B k l=climb B l k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [march,ih,observe_eq,Nat.add_comm k 1,climb_add]
    rfl

private theorem aligned {fixed : Bool} (p q : Nat → List Int)
    (hp : ∀ j, moveLeft B fixed (p j)=p (j+1))
    (hq : ∀ j, (observe B (q j)).mark=q (j+1))
    (i c : Nat) (he : p (i+c)=q (i+c)) :
    let n := align B fixed c i (p i) (q i)
    i≤n ∧ n≤i+c ∧ p n=q n ∧ ∀ j, i≤j → j<n → p j≠q j := by
  induction c generalizing i with
  | zero => rw [align];exact ⟨Nat.le_refl _,Nat.le_refl _,he,fun _ _ _ => by omega⟩
  | succ c ih =>
    rw [align]
    by_cases hh : p i=q i
    · rw [ite_eq_left hh]
      exact ⟨Nat.le_refl _,by omega,hh,fun _ _ _ => by omega⟩
    rw [ite_eq_right hh,hp,hq]
    rw [show i+(c+1)=i+1+c by omega] at he
    obtain ⟨ha,hb,hg,hmin⟩ := ih (i+1) he
    dsimp only
    refine ⟨by omega,by omega,hg,?_⟩
    intro j hj hj'
    by_cases hx : j=i
    · rwa [hx]
    exact hmin j (by omega) hj'

theorem lead_spec (h : Meet B l k) :
    let i := lead B l k
    i≤k ∧ climb B (climb B l i) k=climb B l i ∧
      ∀ j, j<i → climb B l j≠climb B l (j+k) := by
  have hh := aligned (B:=B) (fixed:=false) (climb B l)
    (fun j => climb B l (j+k)) (fun j => by rw [moveLeft,observe_eq];rfl)
    (fun j => by rw [observe_eq,show j+1+k=j+k+1 by omega];rfl)
    0 k (by rw [Nat.zero_add,←Nat.two_mul];exact h)
  dsimp only at hh
  rw [Nat.zero_add] at hh
  rw [lead,march_eq]
  dsimp only
  exact ⟨hh.2.1,by rw [←climb_add];exact hh.2.2.1.symm,
    fun j hj => hh.2.2.2 j (Nat.zero_le _) hj⟩

theorem lap_spec (hk : 0<k) (h : climb B l k=l) :
    let p := lap B l k
    0<p ∧ p≤k ∧ climb B l p=l ∧ ∀ j, 0<j → j<p → climb B l j≠l := by
  have hh := aligned (B:=B) (fixed:=true) (fun _ => l) (climb B l) (fun _ => rfl)
    (fun j => by rw [observe_eq];rfl) 1 (k-1)
    (by rw [show 1+(k-1)=k by omega];exact h.symm)
  dsimp only at hh
  rw [show 1+(k-1)=k by omega] at hh
  rw [lap,observe_eq]
  exact ⟨hh.1,hh.2.1,hh.2.2.1.symm,fun j hj h₀ => Ne.symm (hh.2.2.2 j hj h₀)⟩

#print axioms march_eq
#print axioms lead_spec
#print axioms lap_spec

end LangtonsAnt.FreshPieces.Fold.Code
