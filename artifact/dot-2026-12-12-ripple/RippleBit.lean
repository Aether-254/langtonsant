import LangtonsAnt

/-!
# A static one-bit image of the head position

The signed floor divisions below are Euclidean. Reading the two
neighbors of a phase suffices to recover its read color up to one
fixed bit: the axis parity of the initial state.
-/
namespace LangtonsAnt.Ripple

def mark (p : Point) : Bool :=
  decide (((p.1+1)/2 + p.2/2)%2=1)

def signal (s : State) (n : Nat) : Bool := mark (run s n).pos
def key (s : State) : Bool := decide (axisParity s=1)

theorem key_run (s : State) (n : Nat) : key (run s n)=key s := by
  rw [key,axisParity_run];rfl

private theorem bit_rule (a b k : Int) (c : Bool)
    (h : (a+b)%2=(k+(if c then 1 else 0))%2) :
    (decide (a%2=1) ^^ decide (b%2=1)) = (c ^^ decide (k%2=1)) := by
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at h <;>
    by_cases ha : a%2=1 <;> by_cases hb : b%2=1 <;> by_cases hk : k%2=1 <;>
    simp [ha,hb,hk] <;> omega

theorem local_bit (p : Point) (d : Direction) (c : Bool) :
    (mark p ^^ mark (move (move p d) (turn c d))) =
      (c ^^ decide ((weight (move p d) + if d.horizontal then 1 else 0)%2=1)) := by
  unfold mark
  apply bit_rule
  cases d <;> cases c <;>
    simp [weight,move,turn,Direction.horizontal,Direction.left,Direction.right] <;> omega

/-- No support, periodicity, or heading hypothesis. -/
theorem decode (s : State) (n : Nat) :
    (signal s n ^^ signal s (n+2)) = (readColor s (n+1) ^^ key s) := by
  rw [← key_run s (n+1)]
  exact local_bit (run s n).pos (run s (n+1)).dir (readColor s (n+1))

theorem read (s : State) (n : Nat) :
    readColor s (n+1) = (signal s n ^^ signal s (n+2) ^^ key s) := by
  rw [decode]
  cases readColor s (n+1) <;> cases key s <;> rfl

def Periodic (f : Nat → Bool) (T P : Nat) : Prop := ∀ n, T≤n → f (n+P)=f n

def delta (f : Nat → Bool) (n : Nat) := f n ^^ f (n+2)

theorem delta_iff (s : State) (T P : Nat) :
    Periodic (delta (signal s)) T P ↔ Periodic (readColor s) (T+1) P := by
  have eq (i : Nat) : delta (signal s) i = (readColor s (i+1) ^^ key s) :=
    decode s i
  constructor
  · intro h n hn
    obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
    have he := h i (by omega)
    rw [eq,eq,show i+P+1=i+1+P by omega] at he
    cases ek : key s <;> simpa [ek] using he
  · intro h n hn
    rw [eq,eq,show n+P+1=n+1+P by omega,h _ (by omega)]

theorem reads {s : State} {T P : Nat} (h : Periodic (signal s) T P) :
    Periodic (readColor s) (T+1) P := by
  apply (delta_iff s T P).mp
  intro n hn
  rw [delta,delta,h n hn,show n+P+2=n+2+P by omega,h _ (by omega)]

theorem standard_mark (p v : Point) (h : DiagonalDrift v) :
    mark (p.1+v.1,p.2+v.2) = mark p := by
  unfold mark
  simp only [decide_eq_decide]
  unfold DiagonalDrift at h
  omega

theorem emits {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hv : DiagonalDrift v) : Periodic (signal s) T P := by
  intro n hn
  rw [signal,(h n hn).1]
  exact standard_mark _ _ hv

end LangtonsAnt.Ripple
