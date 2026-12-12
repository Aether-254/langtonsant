import AxialNineWindow

namespace LangtonsAnt.AxialNine

inductive Exit where
  | west (b : Nat)
  | wall
  | bad
  deriving DecidableEq, Repr

def exit : Nat → Nat → Int → Int → Direction → Exit
  | 0,_,_,_,_ => .bad
  | f+1,b,x,y,d =>
    if x<0 then .west b
    else if 11≤x then .bad
    else if y<0 ∨ 8<y then .wall
    else
      let j := idx x y
      let e := turn (b.testBit j) d
      exit f (b ^^^ 2^j) (x+dx e) (y+dy e) e

def Exit.valid (g : Nat → Prop) : Exit → Prop
  | .west b => g b
  | .wall => True
  | .bad => False

theorem exit_exact (g : Nat → Prop) (f b : Nat) (x y : Int) (d : Direction) :
    (exit f b x y d).valid g ↔ check g f b x y d := by
  induction f generalizing b x y d with
  | zero => rfl
  | succ f ih =>
    rw [exit,check]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    apply ih

structure Row where
  b : Nat
  returns : Nat → Nat
  deriving Inhabited

def ports : List Nat := [1,3,5,7]

def witness (f n : Nat) (rows : Nat → Row) (i : Nat) : Bool :=
  ports.all fun y =>
    match exit f (rows i).b 0 y .east with
    | .bad => false
    | .wall => true
    | .west b =>
      let j := (rows i).returns y
      decide (j<n) && b == (rows j).b

def Span (p : Nat → Bool) (l u : Nat) : Prop :=
  ∀ i, l≤i → i<u → p i = true

def scan (p : Nat → Bool) : Nat → Nat → Bool
  | _,0 => true
  | a,k+1 => p a && scan p (a+1) k

theorem Span.of_scan {p : Nat → Bool} {a k : Nat} (h : scan p a k=true) :
    Span p a (a+k) := by
  induction k generalizing a with
  | zero => intro i hi hj; omega
  | succ k ih =>
    intro i hi hj
    obtain ⟨ha,hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : i=a
    · simpa only [e] using ha
    · exact ih hrest i (by omega) (by omega)

theorem Span.join {p : Nat → Bool} {l m u : Nat} (hl : Span p l m) (hr : Span p m u) :
    Span p l u := by
  intro i hi hu
  by_cases h : i<m
  · exact hl i hi h
  · exact hr i (by omega) hu

theorem launchSafe_of_witness {f n : Nat} {rows : Nat → Row}
    (hn : 0<n) (h0 : (rows 0).b=0) (h : Span (witness f n rows) 0 n) :
    LaunchSafe (fun b => ∃ i<n, (rows i).b=b) := by
  refine ⟨⟨0,hn,h0⟩,?_⟩
  rintro b ⟨i,hi,rfl⟩ y hy
  have hy' : y.toNat ∈ ports := by
    simp [ports] at hy ⊢
    omega
  have ht : (y.toNat : Int)=y := by
    simp at hy
    omega
  have hcheck := List.all_eq_true.mp (h i (Nat.zero_le _) hi) y.toNat hy'
  rw [ht] at hcheck
  refine ⟨f,(exit_exact ..).1 ?_⟩
  cases he : exit f (rows i).b 0 y .east with
  | bad => simp [he] at hcheck
  | wall => trivial
  | west v =>
    have hh : (rows i).returns y.toNat < n ∧ v = (rows ((rows i).returns y.toNat)).b := by
      simpa [he] using hcheck
    exact ⟨_,hh.1,hh.2.symm⟩

#print axioms launchSafe_of_witness

end LangtonsAnt.AxialNine
