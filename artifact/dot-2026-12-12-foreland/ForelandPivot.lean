import ForelandFee

/-!
# A late old contact either pays the whole window or funds a restart

No choice of a last contact is necessary. The maximum used
below is the maximum through this particular contact only.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem Clock.pivot (w : Clock F a C) (g : Slope F) (z : Below F s N)
    (l : i<N) (y : height F s i≤F s.pos) (b : a*(C+a)≤i) :
    ((a+1:Nat):Int)*(height F s N-F s.pos)≤(N:Int)+C ∨
    ∃ j, 0<j ∧ j≤N ∧ Below F (run s j) (N-j) ∧
      ((a+1:Nat):Int)*(height F s j-F s.pos)≤(j:Int) := by
  obtain ⟨k,d,m⟩ := maximum F s i
  have v := m 0 (Nat.zero_le _)
  rw [show height F s 0=F s.pos by rfl] at v
  have q := w s k (z.prefix (by omega))
  have c := (g.window s d).2
  have e : (k:Int)+(height F s k-F s.pos)≤i := by omega
  by_cases h : height F s N≤height F s k
  · have t := upgrade (D:=height F s N-F s.pos) q e (by omega)
    exact .inl (by omega)
  obtain ⟨j,x,u,r,p⟩ := g.jump s m (Int.lt_of_not_ge h)
  right
  refine ⟨j,by omega,u,z.restart u (by omega) (fun n l => by have w := p n l;omega),?_⟩
  have t := (g.window s (Nat.le_of_lt x)).1
  rw [show height F s j-F s.pos=height F s k-F s.pos+1 by omega]
  exact advance_fee q e b (by omega)

#print axioms Clock.pivot
end LangtonsAnt.Foreland
