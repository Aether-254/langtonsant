import PulseOverlap

/-!
# Realizing arbitrary streams of two-bit letters

A pair consists of a bit and its opposite. Each pair writes two
virgin sites on a row, moves one step sideways, and then moves
north. This section is deliberately *not* restricted to finite
support. A construction with one mark on each future row gives
a sharpness witness only for unrestricted boards.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Swing

abbrev Word := Nat → Bool

def shift (a : Bool) : Int := if a then -1 else 1

def col (a : Word) : Nat → Int
  | 0 => 0
  | j+1 => col a j+shift (a j)

def start (a : Word) : State :=
  ⟨fun z => let j := z.2.toNat
            if z.1=col a j then a j else !(a j),
   (0,0),.north⟩

def Row (a : Word) (j : Nat) (r : State) : Prop :=
  r.pos=(col a j,(j:Int)) ∧ r.dir=.north ∧
  ∀ p : Point, (j:Int)≤p.2 → r.board p=(start a).board p

variable {a b : Word} {r s : State} {T K j p q m n : Nat}

theorem Row.ink (hr : Row a j r) :
    r.board (col a j,(j:Int))=a j ∧ r.board (col a (j+1),(j:Int))= !(a j) := by
  have h : col a (j+1)≠col a j := by
    rw [col]
    unfold shift
    split <;> omega
  rw [hr.2.2 (col a j,(j:Int)) (Int.le_refl _),hr.2.2 (col a (j+1),(j:Int)) (Int.le_refl _)]
  simp [start,h]

theorem Row.motion (hr : Row a j r) :
    (step r).pos=(col a (j+1),(j:Int)) ∧
    (step r).dir=turn (a j) .north ∧
    (step r).board=flip r.board (col a j,(j:Int)) := by
  change move r.pos (turn (r.board r.pos) r.dir)=(col a (j+1),(j:Int)) ∧
    turn (r.board r.pos) r.dir=turn (a j) .north ∧
    flip r.board r.pos=flip r.board (col a j,(j:Int))
  rw [hr.1,hr.2.1,hr.ink.1,col]
  cases a j <;> simp [turn,move,Direction.right,Direction.left,shift] <;> omega

theorem Row.read (hr : Row a j r) :
    r.board r.pos=a j ∧ (step r).board (step r).pos= !(a j) := by
  have h : (col a (j+1),(j:Int))≠(col a j,(j:Int)) := by
    intro he
    have e := (Prod.mk.inj he).1
    rw [col] at e
    unfold shift at e
    split at e <;> omega
  rw [hr.1,hr.motion.1,hr.motion.2.2]
  exact ⟨hr.ink.1,by simp only [flip,ite_eq_right h,hr.ink.2]⟩

theorem Row.next (hr : Row a j r) : Row a (j+1) (step (step r)) := by
  have hd : turn ((step r).board (step r).pos) (step r).dir=.north := by
    rw [hr.read.2,hr.motion.2.1]
    cases a j <;> rfl
  refine ⟨?_,hd,?_⟩
  · change move (step r).pos (turn ((step r).board (step r).pos) (step r).dir)=_
    rw [hd,hr.motion.1]
    simp [move]
  · intro z hz
    change flip (step r).board (step r).pos z=_
    rw [hr.motion.1,hr.motion.2.2]
    have h₀ : z≠(col a j,(j:Int)) := by intro he;rw [he] at hz;omega
    have h₁ : z≠(col a (j+1),(j:Int)) := by intro he;rw [he] at hz;omega
    simp only [flip,ite_eq_right h₁,ite_eq_right h₀]
    exact hr.2.2 _ (by omega)

theorem rows (a : Word) (j : Nat) : Row a j (run (start a) (2*j)) := by
  induction j with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    exact ih.next

private theorem roof (xs : List Point) : ∃ y : Nat, ∀ z∈xs, z.2<(y:Int) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons z xs ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨y+z.2.toNat+1,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · omega
    · have := hy w hw
      omega

theorem infinite (a : Word) (T : Nat) : ¬FiniteSupport (run (start a) T).board := by
  intro hf
  have hf' := finiteSupport_run _ hf T
  rw [←run_add,←Nat.two_mul] at hf'
  obtain ⟨xs,hx⟩ := hf'
  obtain ⟨y,hy⟩ := roof xs
  let j := T+y
  have hh (z : Point) (hz : z.2=(j:Int)) (hc : (start a).board z=true) : False := by
    have hb := hy z (hx z (by rw [(rows a T).2.2 _ (by unfold j at hz;omega),hc]))
    unfold j at hz
    omega
  have hr : Row a j ⟨(start a).board,(col a j,(j:Int)),.north⟩ :=
    ⟨rfl,rfl,fun _ _ => rfl⟩
  cases h : a j
  · exact hh (col a (j+1),(j:Int)) rfl (hr.ink.2.trans (by rw [h];rfl))
  · exact hh (col a j,(j:Int)) rfl (hr.ink.1.trans h)

#print axioms Row.next
#print axioms rows
#print axioms infinite
end LangtonsAnt.Oblique.Clock.Pulse.Swing

/-!
# An arbitrary onset, including odd ones

Before encoding the desired sequence a, use T filler letters
(2T bits). Start the ant T steps into this run. The requested
tail then starts exactly at time T regardless of its parity.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Swing

def pad (T : Nat) (a : Word) : Word := fun j => if j<T then false else a (j-T)

def witness (T : Nat) (a : Word) : State := run (start (pad T a)) T

def letter (a : Word) (i : Nat) : Bool :=
  if i%2=0 then a (i/2) else !(a (i/2))

variable {a b : Word} {T K j p q m n : Nat}

theorem bits (a : Word) (i : Nat) : readColor (start a) i=letter a i := by
  have h := (rows a (i/2)).read
  change readColor (start a) (2*(i/2))=a (i/2) ∧
    readColor (start a) (2*(i/2)+1)= !(a (i/2)) at h
  unfold letter
  split
  next he => exact (congrArg (readColor (start a)) (show i=2*(i/2) by omega)).trans h.1
  next he => exact (congrArg (readColor (start a)) (show i=2*(i/2)+1 by omega)).trans h.2

theorem witness_bits (T : Nat) (a : Word) (i : Nat) :
    readColor (witness T a) i=letter (pad T a) (T+i) := by
  have he := bits (pad T a) (T+i)
  unfold readColor witness
  unfold readColor at he
  rwa [run_add] at he

theorem initial (a b : Word) (hi : j<T) :
    readColor (witness T a) j=readColor (witness T b) j := by
  rw [witness_bits,witness_bits]
  simp only [letter,pad,ite_eq_left (by omega : (T+j)/2<T)]

theorem tail (T : Nat) (a : Word) (i : Nat) :
    readColor (witness T a) (T+i)=letter a i := by
  rw [witness_bits]
  unfold letter pad
  rw [show (T+(T+i))%2=i%2 by omega,show (T+(T+i))/2=T+i/2 by omega]
  simp only [ite_eq_right (by omega : ¬T+i/2<T),Nat.add_sub_cancel_left]

theorem realizes (ha : ∀ i, a (i+p)=a i) (T : Nat) : Lag T (2*p) (witness T a) := by
  apply Reads.highway
  intro i hi
  obtain ⟨k,rfl⟩ := Nat.le.dest hi
  rw [Nat.add_assoc,tail,tail]
  unfold letter
  rw [show (k+2*p)%2=k%2 by omega,show (k+2*p)/2=k/2+p by omega,ha]

theorem compatible (ha : ∀ i, a (i+p)=a i) (hp : 0<p) (hk : 2*p≤K) (T : Nat) :
    Within T K (witness T a) :=
  ⟨2*p,by omega,hk,realizes ha T⟩

theorem separates (he : ∀ i, i<m → a i=b i) (hn : a m≠b m) (T : Nat) :
    Same (witness T a) (witness T b) (T+2*m) ∧
    readColor (witness T a) (T+2*m)≠readColor (witness T b) (T+2*m) := by
  constructor
  · intro i hi
    by_cases hj : i<T
    · exact initial a b hj
    obtain ⟨k,rfl⟩ := Nat.le.dest (by omega : T≤i)
    rw [tail,tail]
    unfold letter
    rw [he (k/2) (by omega)]
  · rw [tail,tail]
    unfold letter
    rw [ite_eq_left (by omega : 2*m%2=0),ite_eq_left (by omega : 2*m%2=0),show 2*m/2=m by omega]
    exact hn

#print axioms tail
#print axioms realizes
#print axioms compatible
#print axioms separates
end LangtonsAnt.Oblique.Clock.Pulse.Swing

/-!
# Exact unrestricted threshold

For K≥4 put q=⌊K/2⌋−1. In pair units compare repetitions of
A^(q−1) B A and A^(q−1) B. These agree for exactly 2q−1
letters. For K=2,3 constant but distinct letters suffice.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse.Swing

def flag (q p : Nat) : Word := fun j => decide (j%p=q-1)

def Split (T K n : Nat) : Prop :=
  ∃ s t : State, ¬FiniteSupport s.board ∧ ¬FiniteSupport t.board ∧
    Within T K s ∧ Within T K t ∧ Same s t n ∧ readColor s n≠readColor t n

def Identifies (T K n : Nat) : Prop :=
  ∀ s t, Within T K s → Within T K t → Same s t n →
    ∀ i, readColor s i=readColor t i

variable {T K j p q m n : Nat}

theorem cycle (q p i : Nat) : flag q p (i+p)=flag q p i := by
  simp only [flag,Nat.add_mod_right]

theorem agree (hq : 0<q) (i : Nat) (hi : i<2*q-1) : flag q (q+1) i=flag q q i := by
  by_cases h : i<q
  · simp only [flag,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show i<q+1 by omega)]
  have hb : flag q q i=false := by
    rw [show i=i-q+q by omega,cycle]
    simp only [flag,Nat.mod_eq_of_lt (show i-q<q by omega),
      decide_eq_false (by omega : i-q≠q-1)]
  rw [hb]
  by_cases he : i=q
  · subst i
    simp only [flag,Nat.mod_eq_of_lt (show q<q+1 by omega),decide_eq_false (by omega : q≠q-1)]
  · rw [show i=i-(q+1)+(q+1) by omega,cycle]
    simp only [flag,Nat.mod_eq_of_lt (show i-(q+1)<q+1 by omega),
      decide_eq_false (by omega : i-(q+1)≠q-1)]

theorem break_at (hq : 0<q) : flag q (q+1) (2*q-1)≠flag q q (2*q-1) := by
  have hb : flag q q (2*q-1)=true := by
    rw [show 2*q-1=q-1+q by omega,cycle]
    simp [flag,Nat.mod_eq_of_lt (show q-1<q by omega)]
  rw [hb]
  by_cases he : q=1
  · subst q;decide
  rw [show 2*q-1=q-2+(q+1) by omega,cycle]
  simp only [flag,Nat.mod_eq_of_lt (show q-2<q+1 by omega),
    decide_eq_false (by omega : q-2≠q-1)]
  decide

theorem small (T K : Nat) (hk : 2≤K) : Split T K T := by
  have he := separates (a:=fun _ => false) (b:=fun _ => true) (m:=0)
    (by intro i hi;omega) (by decide) T
  rw [show T+2*0=T by omega] at he
  exact ⟨_,_,infinite _ _,infinite _ _,
    compatible (a:=fun _ => false) (p:=1) (fun _ => rfl) (by decide) hk T,
    compatible (a:=fun _ => true) (p:=1) (fun _ => rfl) (by decide) hk T,he⟩

theorem large (hq : 0<q) (hk : 2*(q+1)≤K) (T : Nat) :
    Split T K (T+2*(2*q-1)) := by
  exact ⟨_,_,infinite _ _,infinite _ _,
    compatible (cycle q (q+1)) (by omega) hk T,
    compatible (cycle q q) hq (by omega) T,separates (agree hq) (break_at hq) T⟩

theorem split_last (T K : Nat) (hk : 2≤K) :
    Split T K (needed T K-1) := by
  unfold needed width
  rw [ite_eq_right (by omega)]
  by_cases h : K<4
  · rw [show T+max (2*(K/2)-1) (2*(2*(K/2))-5)-1=T by omega]
    exact small T K hk
  · rw [show T+max (2*(K/2)-1) (2*(2*(K/2))-5)-1=
      T+2*(2*(K/2-1)-1) by omega]
    exact large (by omega) (by omega) T

theorem sharp : Identifies T K n ↔ needed T K≤n := by
  constructor
  · intro h
    by_cases hk : K≤1
    · simp [needed,hk]
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,t,_,_,hs,ht,he,hb⟩ := split_last T K (by omega)
    exact hb (h s t hs ht (he.shorten (by omega)) _)
  · intro hn s t hs ht he
    exact bounded hs ht hn he

#print axioms agree
#print axioms break_at
#print axioms small
#print axioms large
#print axioms split_last
#print axioms sharp
end LangtonsAnt.Oblique.Clock.Pulse.Swing
