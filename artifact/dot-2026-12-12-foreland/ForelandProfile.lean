import DelayedHighway

/-!
# A support-front clock from a bounded-prefix clock

The initial board is allowed to be infinite. Below and Early
refer only to initial black sites actually queried before N,
not to the changing color read there during the run.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def height (F : Point → Int) (s : State) (i : Nat) := F (run s i).pos

def Slope (F : Point → Int) : Prop :=
  ∀ p d, F (move p d)≤F p+1 ∧ F p≤F (move p d)+1

def Below (F : Point → Int) (s : State) (N : Nat) : Prop :=
  ∀ i<N, s.board (run s i).pos=true → height F s i≤F s.pos

def Early (s : State) (N B : Nat) : Prop :=
  ∀ i<N, s.board (run s i).pos=true → i≤B

def Local (F : Point → Int) (L : Nat) (K : Nat → Nat) : Prop :=
  ∀ (s : State) (N B : Nat), Early s N B →
    (L:Int)*(height F s N-F s.pos)≤(N:Int)+K B

def Clock (F : Point → Int) (a C : Nat) : Prop :=
  ∀ (s : State) (N : Nat), Below F s N →
    (a:Int)*(height F s N-F s.pos)≤(N:Int)+C

theorem Slope.one (g : Slope F) (s : State) (i : Nat) :
    height F s (i+1)≤height F s i+1 ∧ height F s i≤height F s (i+1)+1 :=
  g _ (turn (readColor s i) (run s i).dir)

theorem Slope.window (g : Slope F) (s : State) (l : i≤j) :
    height F s j-height F s i≤(j:Int)-i ∧ height F s i-height F s j≤(j:Int)-i := by
  obtain ⟨k,rfl⟩ := Nat.le.dest l
  clear l
  induction k with
  | zero => simp
  | succ k ih =>
    have v := g.one s (i+k)
    rw [←Nat.add_assoc];omega

theorem Slope.start (g : Slope F) : Clock F 1 0 := by
  intro s N _
  have w := (g.window s (Nat.zero_le N)).1
  rw [show height F s 0=F s.pos by rfl] at w
  simpa using w

#print axioms Slope.one
#print axioms Slope.window
#print axioms Slope.start
end LangtonsAnt.Foreland
