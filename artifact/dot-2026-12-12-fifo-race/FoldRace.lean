import FoldMeet

/-!
# Online bit-mask race

The fast pointer verifies two successive live vertices before each
comparison. The slow pointer therefore needs no independent liveness
test. No visited-set table or precomputed capacity is used here.
Timeout is distinct from a certified dead vertex.
-/

namespace LangtonsAnt.FreshPieces.Fold.Code

inductive Outcome where
  | pending
  | dead (index : Nat)
  | met (index : Nat)
  deriving DecidableEq, Repr

def race (B : Nat) : Nat → Nat → List Int → List Int → Outcome
  | 0,_,_,_ => .pending
  | c+1,i,s,f =>
    let a := observe B f
    if a.valid then
      let b := observe B a.mark
      if b.valid then
        let u := (observe B s).mark
        if u=b.mark then .met (i+1)
        else race B c (i+1) u b.mark
      else .dead (2*i+1)
    else .dead (2*i)

def chase (B : Nat) (l : List Int) (c : Nat) := race B c 0 l l

def Correct (B : Nat) (l : List Int) (i c : Nat) : Outcome → Prop
  | .pending => Passing B l (2*(i+c)) ∧
      ∀ j, i<j → j≤i+c → ¬Meet B l j
  | .dead j => 2*i≤j ∧ j<2*(i+c) ∧ Passing B l j ∧ live B (climb B l j)=false
  | .met j => i<j ∧ j≤i+c ∧ Passing B l (2*j) ∧ Meet B l j ∧
      ∀ k, i<k → k<j → ¬Meet B l k

variable {B i c : Nat} {l : List Int} {z : Outcome}

private theorem earlier (hh : Correct B l (i+1) c z) (he : ¬Meet B l (i+1)) :
    Correct B l i (c+1) z := by
  cases z with
  | pending =>
    obtain ⟨hp,hn⟩ := hh
    rw [Correct,show i+(c+1)=i+1+c by omega]
    refine ⟨hp,?_⟩
    intro j hj hj'
    by_cases hx : j=i+1
    · rwa [hx]
    exact hn j (by omega) hj'
  | dead j =>
    obtain ⟨ha,hb,hp,hv⟩ := hh
    exact ⟨by omega,by omega,hp,hv⟩
  | met j =>
    obtain ⟨ha,hb,hp,hm,hn⟩ := hh
    refine ⟨by omega,by omega,hp,hm,?_⟩
    intro k hk hk'
    by_cases hx : k=i+1
    · rwa [hx]
    exact hn k (by omega) hk'

theorem race_correct (h : Passing B l (2*i)) (c : Nat) :
    Correct B l i c (race B c i (climb B l i) (climb B l (2*i))) := by
  induction c generalizing i with
  | zero => exact ⟨h,fun _ _ _ => by omega⟩
  | succ c ih =>
    rw [race,observe_eq]
    dsimp only
    cases ha : live B (climb B l (2*i)) with
    | false =>
      rw [ite_eq_right (by decide : ¬false=true)]
      exact ⟨by omega,by omega,h,ha⟩
    | true =>
      have h₁ := h.more ha
      rw [ite_eq_left rfl,observe_eq]
      dsimp only
      change Correct B l i (c+1)
        (if live B (climb B l (2*i+1)) then
          if (observe B (climb B l i)).mark=climb B l (2*i+2) then .met (i+1)
          else race B c (i+1) (observe B (climb B l i)).mark (climb B l (2*i+2))
        else .dead (2*i+1))
      cases hb : live B (climb B l (2*i+1)) with
      | false =>
        rw [ite_eq_right (by decide : ¬false=true)]
        exact ⟨by omega,by omega,h₁,hb⟩
      | true =>
        have h₂ := h₁.more hb
        rw [show 2*i+1+1=2*(i+1) by omega] at h₂
        rw [ite_eq_left rfl,observe_eq,show 2*i+2=2*(i+1) by omega]
        split
        · next he => exact ⟨by omega,by omega,h₂,he,fun _ _ _ => by omega⟩
        · next he => exact earlier (ih h₂) he

theorem chase_correct (B : Nat) (l : List Int) (c : Nat) :
    Correct B l 0 c (chase B l c) := race_correct (fun _ h => by omega) c

#print axioms race_correct
#print axioms chase_correct

end LangtonsAnt.FreshPieces.Fold.Code
