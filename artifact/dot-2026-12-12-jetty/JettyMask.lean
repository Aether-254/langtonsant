import LangtonsAnt

/-!
# A discovery budget for a short observation in a half-plane

The running masks have one bit per indexed cell. At any stage the
current board may differ from the simulated ink only by undiscovered
black sites in the stock list. The invariant is required only along
the remaining observed prefix, and only strictly inside the left rim.
Repeated visits never incur a second charge.
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 800000
variable {i q n : Nat} {d : Direction} {s : State} {ps : List Point}
  {seen ink : Nat}

def point (i : Nat) : Point := (((i%20:Nat):Int)-1,((i/20:Nat):Int)-7)

def hop (q : Nat) : Direction → Nat
  | .east => q+1
  | .west => q-1
  | .north => q+20
  | .south => q-20

theorem inject (h : point i=point q) : i=q := by
  simp only [point,Prod.mk.injEq] at h
  omega

theorem motion (x : 0<q%20) (t : q%20<19) (y : 20≤q) (d : Direction) :
    move (point q) d=point (hop q d) := by
  cases d <;> apply Prod.ext <;> simp only [move,point,hop] <;> omega

theorem suffix (s : State) (k : Nat) : run (step s) k=run s (k+1) := by
  rw [Nat.add_comm,run_add]
  rfl

def Indexed (s : State) (n seen ink : Nat) (ps : List Point) :=
  ∀ k<n, ∀ i, 0<i%20 → (run s k).pos=point i →
    s.board (point i)=ink.testBit i ∨
    s.board (point i)=true ∧ ink.testBit i=false ∧
      seen.testBit i=false ∧ point i∈ps

theorem Indexed.normal (b : Indexed s (n+1) seen ink ps) (z : s.pos=point q)
    (c : s.board (point q)=ink.testBit q) :
    Indexed (step s) n (seen ||| 2^q) (ink ^^^ 2^q) ps := by
  intro j l i a e
  rw [suffix] at e
  have r := b (j+1) (by omega) i a e
  change flip s.board s.pos (point i)=_ ∨ flip s.board s.pos (point i)=_ ∧ _
  rw [z,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases h : i=q
  · subst i
    left
    simp [c]
  have p : point i≠point q := fun v => h (inject v)
  simpa [flip_other _ p,h,Ne.symm h] using r

theorem Indexed.new (b : Indexed s (n+1) seen ink ps) (z : s.pos=point q)
    (c : s.board (point q)=true) (f : ink.testBit q=false) :
    Indexed (step s) n (seen ||| 2^q) ink (ps.erase (point q)) := by
  intro j l i a e
  rw [suffix] at e
  have r := b (j+1) (by omega) i a e
  change flip s.board s.pos (point i)=_ ∨ flip s.board s.pos (point i)=_ ∧ _
  rw [z,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases h : i=q
  · subst i
    left
    simp [c,f]
  have p : point i≠point q := fun v => h (inject v)
  simpa [flip_other _ p,h,Ne.symm h,List.mem_erase_of_ne p] using r

#print axioms inject
#print axioms motion
#print axioms Indexed.normal
#print axioms Indexed.new
end LangtonsAnt.Pigment.Jetty
