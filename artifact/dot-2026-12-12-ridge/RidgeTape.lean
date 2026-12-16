import RidgeStop
namespace LangtonsAnt.Oblique.Ridge

def Inner (A Y : Int) (a : Board) (q z : Nat) : Prop :=
  ∀ k h : Nat, q ≤ k → k+h ≤ 12 → ∀ p : Point, p.1 = A+k+h → weight p = Y+h →
    a p = z.testBit (index k h)

def Top (A Y : Int) (a : Board) (w : Nat) : Prop :=
  ∀ h : Nat, 0 < h → h ≤ 12 → ∀ p : Point, p.1 = A+h → weight p = Y+h →
    a p = w.testBit (h-1)

variable {A Y : Int} {s : State} {a : Board} {k h q z w i : Nat} {d : Direction} {p : Point}

theorem Inner.read (hi : Inner A Y s.board q z) (ht : At s A Y k h d)
    (hq : q ≤ k) (hk : k+h ≤ 12) :
    s.board s.pos = z.testBit (index k h) :=
  hi k h hq hk _ ht.col ht.height

theorem Inner.forget (hi : Inner A Y a q z) (hle : q ≤ i) :
    Inner A Y a i (project i z) := by
  intro k h hq hk p hp hw
  rw [hi k h (by omega) hk p hp hw,project,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have hh : index k h ≥ 13*i := by unfold index; omega
  simp only [decide_eq_true hh,Bool.true_and,show 13*i+(index k h-13*i)=index k h by omega]

theorem Inner.bump (hi : Inner A Y s.board q z) (ht : At s A Y k h d)
    (hk : k+h ≤ 12) :
    Inner A Y (step s).board q (z ^^^ 2^index k h) := by
  intro l j hu hv r hr hh
  have he : index k h = index l j ↔ r = s.pos := by
    have hc := ht.col
    have hw := ht.height
    constructor
    · intro hij
      unfold index at hij
      unfold weight at hh hw
      apply Prod.ext <;> omega
    · intro h'
      subst r
      rw [show l=k by omega,show j=h by omega]
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←hi l j hu hv r hr hh]
  change flip s.board s.pos r = _
  by_cases h' : r=s.pos
  · subst r; simp [he]
  · simp [flip_other _ h',mt he.mp h']

theorem Inner.keep (hi : Inner A Y a q z) (hp : p.1-A-(weight p-Y)<q) :
    Inner A Y (flip a p) q z := by
  intro k h hk hl r hr hh
  rw [flip_other _ (by intro he;subst r;omega : r ≠ p),hi k h hk hl r hr hh]

theorem Top.keep (ha : Top A Y a w) (hp : p.1-A ≠ weight p-Y) :
    Top A Y (flip a p) w := by
  intro j hj hv r hr hh
  rw [flip_other _ (by intro he;subst r;omega : r ≠ p),ha j hj hv r hr hh]

theorem Top.read (ha : Top A Y s.board w) (ht : At s A Y 0 h d)
    (hh : 0 < h) (hu : h ≤ 12) :
    s.board s.pos = w.testBit (h-1) :=
  ha h hh hu _ (by have := ht.col;omega) ht.height

theorem Top.bump (ha : Top A Y s.board w) (ht : At s A Y 0 h d) (hh : 0 < h) :
    Top A Y (step s).board (w ^^^ 2^(h-1)) := by
  intro j hj hv r hr hy
  have he : h-1=j-1 ↔ r=s.pos := by
    have hc := ht.col
    have hw := ht.height
    constructor
    · intro hij
      unfold weight at hy hw
      apply Prod.ext <;> omega
    · intro h'
      subst r
      omega
  rw [Nat.testBit_xor,Nat.testBit_two_pow,←ha j hj hv r hr hy]
  change flip s.board s.pos r = _
  by_cases h' : r=s.pos
  · subst r; simp [he]
  · simp [flip_other _ h',mt he.mp h']

end LangtonsAnt.Oblique.Ridge
