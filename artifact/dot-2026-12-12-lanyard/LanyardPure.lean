import LanyardClean

/-!
# A pure run of consecutive 28-update gaps

Here L counts actual consecutive gaps. The bound is stronger
than the general settled-tiles version because no tile can
contain two gaps in the absence of exceptional leaders.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

def Pure (τ : Nat → Nat) (j L : Nat) := ∀ i, j≤i → i<j+L → τ (i+1)=τ i+28

theorem Clear.chain (c : Clear τ N) (l : cut τ (j+n)≤N) (h : Stretch τ j n) :
    cut τ j+n≤N ∧ Pure τ (cut τ j) n := by
  have g (k : Nat) (a : k<n) : τ (cut τ (j+k)+1)=τ (cut τ (j+k))+28 := by
    have v := cut_next τ (j+k)
    have m := cut_mono τ (show j+k+1≤j+n by omega)
    exact c.exact (by omega) (h (j+k) (by omega) (by omega))
  have y (k : Nat) (a : k≤n) : cut τ (j+k)=cut τ j+k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have b := g k (by omega)
      change advance τ (cut τ (j+k))=cut τ j+k+1
      rw [advance,ite_eq_left (by omega),ih (by omega)]
  refine ⟨by rw [←y n (by omega)];exact l,?_⟩
  intro i u v
  obtain ⟨k,rfl⟩ := Nat.le.dest u
  rw [←y k (by omega)]
  exact g k (by omega)

theorem Block.pure (z : Block f r τ x N) (a : Prices f) (c : Clear τ N) {Q L : Nat}
    (e : τ N+8≤τ 0+28*N+2*Q) (g : (Q+1)*(L+1)≤N) :
    ∃ i, i+L≤N ∧ Pure τ i L := by
  obtain ⟨m,h⟩ := last τ N
  have b := z.final a c h
  rw [Nat.mul_succ] at g
  obtain ⟨j,l,y⟩ := find (τ:=τ) (m:=m) (Q:=Q) (L:=L) (by omega) (by omega)
  exact ⟨cut τ j,c.chain (Nat.le_trans (cut_mono τ l) h.1) y⟩

#print axioms Clear.chain
#print axioms Block.pure
end LangtonsAnt.Pigment.Lanyard
