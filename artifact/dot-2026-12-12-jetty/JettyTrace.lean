import JettyMask
import FiniteAnt

/-!
# Positive witnesses for the latest possible first west crossing
-/
namespace LangtonsAnt.Pigment.Jetty
set_option maxHeartbeats 800000
variable {s : State} {n q ink : Nat} {d : Direction}

def follow : Nat → Nat → Direction → Nat → Bool
  | 0,_,_,_ => true
  | n+1,q,d,ink =>
    let b := turn (ink.testBit q) d
    decide (0<q%20) && decide (q%20<19) && decide (20≤q) &&
      follow n (hop q b) b (ink ^^^ 2^q)

def Held (s : State) (n : Nat) : Prop := ∀ i<n, 0≤(run s i).pos.1

theorem replay (z : s.pos=point q) (a : ∀ i, s.board (point i)=ink.testBit i)
    (e : follow n q s.dir ink=true) : Held s n := by
  induction n generalizing q s ink with
  | zero => intro i w;omega
  | succ n ih =>
    simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨x,t⟩,y⟩,k⟩ := e
    have h : Held (step s) n := by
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
    | zero =>
      rw [run_zero,z,point]
      simp only
      omega
    | succ i =>
      rw [←suffix]
      exact h i (by omega)

def pack : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| pack is

theorem bit (ns : List Nat) (i : Nat) : (pack ns).testBit i=true ↔ i∈ns := by
  induction ns with
  | nil => simp [pack]
  | cons j js ih =>
    simp only [pack,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,List.mem_cons,ih]
    simp [eq_comm]

def sample (ns : List Nat) : FiniteState := ⟨ns.map point,(0,0),.east⟩

theorem witnessed {ns : List Nat} (e : follow n 141 .east (pack ns)=true) :
    Held (sample ns).toState n := by
  apply replay (q:=141) (ink:=pack ns) (by rfl) _ e
  intro i
  apply Bool.eq_iff_iff.mpr
  change decide (point i∈ns.map point)=true ↔ _
  rw [decide_eq_true_eq,List.mem_map,bit]
  constructor
  · rintro ⟨k,l,h⟩
    exact inject h ▸ l
  exact fun l => ⟨i,l,rfl⟩

#print axioms replay
#print axioms bit
#print axioms witnessed
end LangtonsAnt.Pigment.Jetty
