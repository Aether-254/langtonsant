import ForelandLocal

/-!
# Every signed diagonal, every observed window

H is a common ceiling for the earlier path and the initially
black queried sites. It need not describe an axis-aligned box,
and the whole board may contain black cells above H.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def face (r : Direction) (p : Point) := weight (rotatePoint (inverseRotation r) p)

def cutoff (r : Direction) (H : Int) (p : Point) := max H (face r p)

theorem cutoff_slope (r : Direction) (H : Int) : Slope (cutoff r H) := by
  intro p d
  simp only [cutoff,face,rotatePoint_move]
  cases rotateDir (inverseRotation r) d <;> simp only [weight,move] <;> omega

theorem cutoff_scale (r : Direction) (H : Int) : Scale (cutoff r H) 21 := by
  intro p q
  rw [←rot_box (inverseRotation r)]
  unfold cutoff face weight
  have x := (Nat.max_le.mp (Nat.le_refl (box (rotatePoint (inverseRotation r) p)
    (rotatePoint (inverseRotation r) q))))
  omega

theorem diagonal (u : EastClock) (r : Direction) (H : Int) (l : i≤N)
    (a : ∀ t≤i, face r (run s t).pos≤H)
    (w : ∀ t<N, s.board (run s t).pos=true → face r (run s t).pos≤H) :
    21*(face r (run s N).pos-H)≤(N:Int)-i+cost 21 := by
  have y (j : Nat) (m : j≤i) : height (cutoff r H) s j=H :=
    Int.max_eq_left (a j m)
  have b : cutoff r H s.pos=H := y 0 (Nat.zero_le _)
  have f : Below (cutoff r H) s N := by
    intro t e k
    rw [b]
    exact Int.max_le.mpr ⟨Int.le_refl _,w t e k⟩
  have d := f.restart l (by rw [b,y i (by omega)];omega)
    (fun t e => by rw [y t (by omega),y i (by omega)];omega)
  have v := (cutoff_scale r H).clock (cutoff_slope r H) u _ _ d
  unfold height at v
  rw [←run_add,show i+(N-i)=N by omega,show cutoff r H (run s i).pos=H from y i (by omega)] at v
  unfold cutoff at v
  omega

#print axioms cutoff_slope
#print axioms cutoff_scale
#print axioms diagonal
end LangtonsAnt.Foreland
