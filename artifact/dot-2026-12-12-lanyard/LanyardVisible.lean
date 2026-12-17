import LanyardMiss

/-!
# No query beyond the endpoint affects a completed block

The schedule is represented by total functions. When the
extension after N changes, all earlier completed blocks retain
their original cut positions and classifications.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

variable {σ : Nat → Nat}

def Past (τ σ : Nat → Nat) (N : Nat) := ∀ i≤N, τ i=σ i

theorem Past.symm (a : Past τ σ N) : Past σ τ N := fun i l => (a i l).symm

theorem Past.visible (a : Past τ σ N) (l : advance τ i≤N) :
    advance σ i=advance τ i ∧ (Tile σ i ↔ Tile τ i) := by
  have g := step τ i
  have u := a i (by omega)
  have v := a (i+1) (by omega)
  by_cases b : i+2≤N
  · simp only [advance,Tile,u,v,a (i+2) b,and_self]
  have h : τ i+28≤τ (i+1) := by
    unfold advance at l
    split at l
    · assumption
    split at l <;> omega
  simp [advance,Tile,←u,←v,h,
    show τ (i+1)≠τ i+10 by omega,show τ (i+1)≠τ i+22 by omega]

theorem Past.prefix_eq (a : Past τ σ N) (l : cut τ m≤N) :
    cut σ m=cut τ m ∧ misses σ m=misses τ m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    have g := cut_next τ m
    obtain ⟨c,d⟩ := ih (by omega)
    obtain ⟨x,y⟩ := a.visible (i:=cut τ m) l
    simp only [cut,misses,c,d,x,y,and_self]

#print axioms Past.symm
#print axioms Past.visible
#print axioms Past.prefix_eq
end LangtonsAnt.Pigment.Lanyard
