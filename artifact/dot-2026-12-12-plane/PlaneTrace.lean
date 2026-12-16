import PlaneSearch
import JettyTrace

/-!
# Check a realizing trajectory against the same geometric event
-/
namespace LangtonsAnt.Pigment.Plane
open Jetty
set_option maxHeartbeats 750000
variable {s : State} {n q ink : Nat} {goal : Point → Bool}

def path (goal : Point → Bool) : Nat → Nat → Direction → Nat → Bool
  | 0,_,_,_ => true
  | n+1,q,d,ink =>
    let b := turn (ink.testBit q) d
    !goal (off (point q)) && decide (0<q%20) && decide (q%20<19) && decide (20≤q) &&
      path goal n (hop q b) b (ink ^^^ 2^q)

def Avoid (goal : Point → Bool) (s : State) (n : Nat) : Prop :=
  ∀ k<n, goal (off (run s k).pos)=false

theorem replay (z : s.pos=point q) (a : ∀ i, s.board (point i)=ink.testBit i)
    (e : path goal n q s.dir ink=true) : Avoid goal s n := by
  induction n generalizing q s ink with
  | zero => intro i w;omega
  | succ n ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at e
    obtain ⟨⟨⟨⟨f,x⟩,t⟩,y⟩,k⟩ := e
    have h : Avoid goal (step s) n := by
      have m : (step s).pos=point (hop q (turn (ink.testBit q) s.dir)) := by
        simp only [step,z,motion (q:=q) x t y,a]
      apply ih m (ink:=ink ^^^ 2^q)
      · intro i
        change flip s.board s.pos (point i)=_
        rw [z,Nat.testBit_xor,Nat.testBit_two_pow]
        by_cases g : i=q
        · subst i;simp [a]
        have b : point i≠point q := fun w => g (inject w)
        simp [flip_other _ b,a,Ne.symm g]
      simpa only [step,z,a] using k
    intro i l
    cases i with
    | zero => rwa [run_zero,z]
    | succ i =>
      rw [←suffix]
      exact h i (by omega)

def sample (ns : List Nat) : FiniteState := ⟨ns.map point,(10,10),.east⟩

theorem witness {ns : List Nat} (e : path goal n 351 .east (pack ns)=true) :
    Avoid goal (sample ns).toState n := by
  apply replay (q:=351) (ink:=pack ns) (by rfl) _ e
  intro i
  apply Bool.eq_iff_iff.mpr
  change decide (point i∈ns.map point)=true ↔ _
  rw [decide_eq_true_eq,List.mem_map,bit]
  constructor
  · rintro ⟨k,l,h⟩
    exact inject h ▸ l
  exact fun l => ⟨i,l,rfl⟩

#print axioms replay
#print axioms witness
end LangtonsAnt.Pigment.Plane
