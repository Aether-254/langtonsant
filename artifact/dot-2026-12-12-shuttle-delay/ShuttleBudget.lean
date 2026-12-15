import ShuttlePair

/-!
# Tracking color and height during a shuttle passage

A budget bounds the running net number of white reads minus black
reads, including *both* endpoints, and fixes the final value exactly.
In reversed coordinates the signs of both height and balance reverse
(height is reflected across −1/2). This allows the same tip proof to
control both sides of the shuttle.
-/
namespace LangtonsAnt.Shuttle

def bill (b : Bool) : Int := if b then -1 else 1

def balance (v : Bool) (s : State) : Nat → Int
  | 0 => 0
  | k+1 => balance v s k + bill (((run s k).board (run s k).pos) != v)

theorem balance_add (v : Bool) (s : State) (n m : Nat) :
    balance v s (n+m) = balance v s n + balance v (run s n) m := by
  induction m with
  | zero => simp [balance]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [balance,ih,run_add,Int.add_assoc]

theorem balance_rev (v : Bool) (s : State) (n : Nat) :
    balance (!v) s n = -balance v s n := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    simp only [balance,ih]
    cases v <;> cases (run s n).board (run s n).pos <;> simp [bill] <;> omega

theorem height_rev (v : Bool) (y : Int) : height (!v) y = -1-height v y := by
  cases v <;> simp [height] <;> omega

theorem height_twice (v : Bool) (y : Int) : height v (height v y)=y := by
  cases v <;> simp [height] <;> omega

structure Budget where
  low : Int
  high : Int
  net : Int

def Budget.join (b c : Budget) : Budget :=
  ⟨min b.low (b.net+c.low), max b.high (b.net+c.high), b.net+c.net⟩

def Budget.rev (b : Budget) : Budget := ⟨-b.high,-b.low,-b.net⟩

def Budget.fits (b c : Budget) := c.low≤b.low ∧ b.high≤c.high ∧ b.net=c.net

instance (b c : Budget) : Decidable (b.fits c) := by unfold Budget.fits;infer_instance

def pairBill (r : Ink) (i j : Port) : Budget :=
  let p := bill (r i)
  let q := p + bill (r j)
  ⟨min 0 (min p q),max 0 (max p q),q⟩

structure Arc (v : Bool) (s t : State) (n : Nat) (lo hi : Int) (b : Budget) : Prop where
  walk : Walk s t n
  net : balance v s n=b.net
  bound : ∀ k, k≤n →
    lo ≤ height v (run s k).pos.2 ∧ height v (run s k).pos.2 ≤ hi ∧
    b.low ≤ balance v s k ∧ balance v s k ≤ b.high

variable {v : Bool} {s t u : State} {n m : Nat} {lo hi lo' hi' : Int} {b c : Budget}

theorem Arc.join (a : Arc v s t n lo hi b) (d : Arc v t u m lo' hi' c) :
    Arc v s u (n+m) (min lo lo') (max hi hi') (b.join c) := by
  refine ⟨a.walk.join d.walk,?_,?_⟩
  · rw [balance_add,a.walk.1,a.net,d.net];rfl
  · intro k hk
    simp only [Budget.join]
    by_cases h : k≤n
    · have := a.bound k h
      omega
    · rw [show k=n+(k-n) by omega,balance_add,run_add,a.walk.1,a.net]
      have := d.bound (k-n) (by omega)
      omega

theorem Arc.trim (a : Arc v s t n lo hi b) (he : lo'≤lo ∧ hi≤hi') (hb : b.fits c) :
    Arc v s t n lo' hi' c := by
  refine ⟨a.walk,a.net.trans hb.2.2,?_⟩
  intro k hk
  have hh := a.bound k hk
  unfold Budget.fits at hb
  omega

theorem Arc.reverse (a : Arc v s t n lo hi b) :
    Arc (!v) s t n (-1-hi) (-1-lo) b.rev := by
  refine ⟨a.walk,?_,?_⟩
  · rw [balance_rev,a.net];rfl
  · intro k hk
    have := a.bound k hk
    simp only [Budget.rev,balance_rev,height_rev]
    omega

theorem Arc.still (h : Inside s) (lo hi : Int)
    (hy : lo ≤ height v s.pos.2 ∧ height v s.pos.2 ≤ hi)
    (hc : b.low ≤ 0 ∧ 0 ≤ b.high ∧ b.net = 0) : Arc v s s 0 lo hi b := by
  refine ⟨⟨rfl,?_⟩,hc.2.2.symm,?_⟩
  · intro k hk
    rw [show k=0 by omega]
    exact h
  · intro k hk
    rw [show k=0 by omega]
    exact ⟨hy.1,hy.2,hc.1,hc.2.1⟩

theorem arc_pair {up w : Bool} {y : Int} {i j : Port} {r r' : Ink}
    (hp : s.pos=cell v y i) (hd : s.dir=aim v up) (hm : Mark v s.board y r)
    (hu : Valid up i r w j r') (hw : Walk s t 2)
    (hz : lo ≤ y ∧ y ≤ hi ∧ lo ≤ (if w then y+1 else y-1) ∧
      (if w then y+1 else y-1) ≤ hi) :
    Arc v s t 2 lo hi (pairBill r i j) := by
  have hx := hu.1
  have hij : j ≠ i := by intro he;subst j;split at hx <;> omega
  have hne := mt (cell_iff v y j i).mp hij
  have hp' : (step s).pos = cell v y j := by
    change move s.pos (turn (s.board s.pos) s.dir) = _
    rw [hp,hd,hm i,(first v up (r i) y i j hx).2]
  have hb' : (step s).board = flip s.board (cell v y i) := congrArg (flip s.board) hp
  have h₁ : balance v s 1=bill (r i) := by
    change (0:Int)+bill (s.board s.pos != v) = _
    rw [hp,hm i]
    cases v <;> cases r i <;> rfl
  have h₂ : balance v s 2=bill (r i)+bill (r j) := by
    change balance v s 1+bill ((step s).board (step s).pos != v)=_
    rw [h₁,hp',hb',flip_other _ hne,hm j]
    cases v <;> cases r j <;> rfl
  have hp'' : (run s 2).pos = cell v (if w then y+1 else y-1) j :=
    (pair hp hd hm hu).2.1
  refine ⟨hw,h₂,?_⟩
  intro k hk
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl
  · change lo ≤ height v s.pos.2 ∧ height v s.pos.2 ≤ hi ∧
      (pairBill r i j).low ≤ 0 ∧ 0 ≤ (pairBill r i j).high
    simp only [hp,cell,height_twice,pairBill]
    omega
  · rw [h₁]
    change lo ≤ height v (step s).pos.2 ∧ height v (step s).pos.2 ≤ hi ∧ _
    simp only [hp',cell,height_twice,pairBill]
    omega
  · simp only [hp'',cell,height_twice,h₂,pairBill]
    omega

end LangtonsAnt.Shuttle
