import CapstanFlux

/-!
# Restart at the highest dirty cut

Only ink strictly east of the cut is cleared; the arrival
column stays intact. Old flips to the west are not charged.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem last (u : Rate b d) (c : Ceiling s N (x s j))
    (m : j≤N) (a : s.pos.1<x s j) (w : ∀ k<j, x s k<x s j) :
    b*(x s N-x s j).toNat + flux s s.pos.1 j ≤ flux s s.pos.1 N + d := by
  have z : Below (fun p => max (x s j) p.1) s N := by
    intro i l g
    change max (x s j) (x s i)≤max (x s j) s.pos.1
    have e := c _ l g
    omega
  have dd := z.restart m (by change max _ s.pos.1≤max _ (x s j);omega)
    (fun i l => by change max _ (x s i)≤max _ (x s j);have e := w i l;omega)
  have e : Below Prod.fst (run s j) (N-j) := by
    intro i l g
    have v := dd i l g
    change max (x s j) (run (run s j) i).pos.1≤max (x s j) (x s j) at v
    change (run (run s j) i).pos.1≤x s j;omega
  have y := u.clean e
  change b*(x (run s j) (N-j)-x s j).toNat≤flux _ (x s j) _+d at y
  rw [show x (run s j) (N-j)=x s N by
    unfold x; rw [←run_add,show j+(N-j)=N by omega]] at y
  have u₀ := wider (run s j) (N-j) (Int.le_of_lt a)
  have u₁ := add s s.pos.1 j (N-j)
  rw [Nat.add_sub_of_le m] at u₁
  omega

theorem Rate.cover (u : Rate b d) (a : Cover s N xs) :
    b*(x s N-s.pos.1).toNat≤flux s s.pos.1 N + d*(xs.length+1) := by
  induction N using Nat.strongRecOn generalizing xs with
  | ind N ih =>
    rcases top s N with c|⟨i,l,g,z,c⟩
    · have w := u.clean (show Below Prod.fst s N from c)
      rw [Nat.mul_succ];omega
    obtain ⟨j,_,m,e,w⟩ := first z (Int.le_refl (x s i))
    have v := a i l g z
    have h := ih j (by omega) (drop a (by omega) w)
    have pos : 0<xs.length := List.length_pos_of_mem v
    rw [List.length_erase_of_mem v,show xs.length-1+1=xs.length by omega] at h
    have t := last u (j:=j) (by rw [e];exact c) (by omega)
      (by rw [e];exact z) (by rw [e];exact w)
    have h' := Nat.mul_le_mul_left b (show
      (x s N-s.pos.1).toNat ≤ (x s j-s.pos.1).toNat+(x s N-x s j).toNat by omega)
    rw [Nat.mul_add,e] at h'
    rw [e] at h t
    rw [Nat.mul_succ d xs.length];omega

#print axioms last
#print axioms Rate.cover
end LangtonsAnt.Foreland.Capstan
