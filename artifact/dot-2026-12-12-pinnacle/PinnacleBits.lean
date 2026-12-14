import PinnacleStop

namespace LangtonsAnt.Oblique.Pinnacle
open WidthTen Wall Mirror

variable {X B : Int} {s : State} {N k b x h : Nat} {e : Bool}

private theorem bit {u v : Int} {i : Nat} (ht : Scene false X B s b x h e)
    (hu : 1 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ 10) (hi : 11*(u-1).toNat+v.toNat=i) :
    s.board (pt X B u v) = b.testBit i := by
  have hh := ht.tape (pt X B u v) (by simp only [pt]; omega)
    (by rw [pt_weight]; omega) (by rw [pt_weight]; omega)
  rw [pt_weight,show (pt X B u v).1-(X+1) = u-1 by simp only [pt];omega,
    show B+v-B=v by omega,hi] at hh
  exact hh

theorem clash (hg : Stop s X B 1) (ht : Scene false X B s b x h e)
    (hx : (step s).pos.1 = X+8) (hy : weight (step s).pos = B+11)
    (hs : b.testBit 87 = true)
    (htip : b.testBit 76 = false ∨ b.testBit 75 = true) : False := by
  have hi : s.pos.1 = X+8 := by
    have hp := ht.xpos
    have hd := ht.facing
    change (move s.pos (turn (s.board s.pos) s.dir)).1 = X+8 at hx
    rw [hd] at hx
    cases e <;> cases hc : s.board s.pos <;> rw [hc] at hx <;> exact hx
  have hb : Bounded B s := hg.band 0 (by decide) (show X-1 ≤ s.pos.1 by omega)
  unfold Bounded at hb
  have mv : (step s).pos = move s.pos (step s).dir := rfl
  have hd : (step s).dir = .north ∧ s.pos = pt X B 8 10 := by
    rw [mv] at hx hy
    cases d : (step s).dir <;> rw [d] at hx hy <;>
      simp only [weight,move] at hx hy hb <;> try omega
    exact ⟨rfl,Prod.ext hi (by simp only [pt];omega)⟩
  have hp : (step s).pos = pt X B 8 11 := by
    apply Prod.ext <;> simp only [pt] <;> unfold weight at hy <;> omega
  apply hg.deny hp hd.1
  have c : s.board (pt X B 8 10) = true :=
    (bit (u:=8) (v:=10) ht (by decide) (by decide) (by decide) (by decide)).trans hs
  change Burns X B (flip s.board s.pos)
  rw [hd.2]
  refine ⟨by rw [flip_same,c];rfl,?_⟩
  rcases htip with h₀|h₁
  · left
    rw [flip_other _ (by simp [pt_eq])]
    exact (bit ht (by decide) (by decide) (by decide) (by decide)).trans h₀
  · right
    rw [flip_other _ (by simp [pt_eq])]
    exact (bit ht (by decide) (by decide) (by decide) (by decide)).trans h₁

end LangtonsAnt.Oblique.Pinnacle
