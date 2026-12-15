import RibbonCover

/-!
# Transpose the two retained strips at a change of leading axis

The new coordinates are u′=v+2, v′=u. Two leading white columns are
prepended. The two low bits in every transposed row must be cleared
even when old rows had bits at their far end.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def high : Nat → Nat
  | 0 => 0
  | n+1 => Nat.lor (Nat.shiftLeft (high n) 32) 0xfffffffc

def newX (W Y : Nat) := Nat.mod (Nat.shiftLeft Y 64) (Nat.shiftLeft 1 (Nat.mul 32 W))

def newY (H X : Nat) := Nat.land (Nat.shiftLeft X 2) (high H)

private theorem word (i : Nat) :
    Nat.testBit 0xfffffffc i=(decide (i<32) && decide (2≤i)) := by
  rw [show 0xfffffffc=(2^32-1 : Nat) ^^^ (2^2-1) by decide,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases he : i<2
  · simp [he,show i<32 by omega,Nat.not_le.mpr he]
  simp [he,Nat.le_of_not_gt he]

theorem high_bit {u : Nat} (hu : u<32) (H v : Nat) :
    (high H).testBit (atCell v u)=(decide (v<H) && decide (2≤u)) := by
  induction H generalizing v with
  | zero => simp [high]
  | succ H ih =>
    change ((high H <<< 32) ||| 0xfffffffc).testBit (atCell v u) = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,word]
    cases v with
    | zero =>
      rw [show atCell 0 u=u by change 32*0+u=u;omega]
      simp [hu,Nat.not_le.mpr hu]
    | succ v =>
      have he : 32≤atCell (v+1) u := by change 32≤32*(v+1)+u;omega
      have hs : atCell (v+1) u-32=atCell v u := by change 32*(v+1)+u-32=32*v+u;omega
      simp [he,hs,Nat.not_lt.mpr he,ih]

theorem newX_bit {u v W Y : Nat} (hu : u<W) (hv : v<32) :
    (newX W Y).testBit (atCell u v)=
      (decide (2≤u) && Y.testBit (atCell (u-2) v)) := by
  change ((Y <<< 64) % (1 <<< (32*W))).testBit (atCell u v)=_
  rw [Nat.shiftLeft_eq 1,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  have he : atCell u v<32*W := by change 32*u+v<32*W;omega
  rw [decide_eq_true he,Bool.true_and]
  by_cases hk : 2≤u
  · have hs : 64≤atCell u v := by change 64≤32*u+v;omega
    have ht : atCell u v-64=atCell (u-2) v := by change 32*u+v-64=32*(u-2)+v;omega
    rw [ht,decide_eq_true hs,decide_eq_true hk]
  rw [decide_eq_false hk,decide_eq_false (show ¬64≤atCell u v by change ¬64≤32*u+v;omega)]
  rfl

theorem newY_bit {u v H X : Nat} (hu : u<32) (hv : v<H) :
    (newY H X).testBit (atCell v u)=
      (decide (2≤u) && X.testBit (atCell v (u-2))) := by
  change ((X <<< 2) &&& high H).testBit (atCell v u)=_
  rw [Nat.testBit_and,Nat.testBit_shiftLeft,high_bit hu,decide_eq_true hv,Bool.true_and]
  by_cases hk : 2≤u
  · have hs : 2≤atCell v u := by change 2≤32*v+u;omega
    have ht : atCell v u-2=atCell v (u-2) := by change 32*v+u-2=32*v+(u-2);omega
    simp [hs,ht,hk]
  simp [hk]

def Blank (s : State) (f : Chart) : Prop :=
  ∀ p : Point, f.u p≤1 ∨ f.v p<0 → s.board p=false

variable {s : State} {f : Chart} {b : Batch} {i x y m j W H : Nat} {z : Bool}

theorem beyond (h : Arc s j z) (hi : i≤duration z)
    {p : Point} (hp : (chart s j z).u p<0) : (run s (j+i)).board p=false := by
  induction i with
  | zero => exact h.clear p (.inl (by omega))
  | succ i ih =>
    have ht := h.ceiling (i:=i) (by omega)
    have he : p≠(run s (j+i)).pos := by intro he;rw [he] at hp;split at ht <;> omega
    rw [←Nat.add_assoc,run_succ]
    change flip _ _ _=_
    rw [flip_other _ he];exact ih (by omega)

theorem end_blank (h : Arc s j z) :
    Blank (run s (j+duration z)) (chart s (j+duration z) (!z)) := by
  intro p hp
  rcases hp with hu|hv
  · apply h.right.first.clear _ (Nat.le_refl _) p
    simp only [chart,Chart.u] at hu;omega
  rw [h.transpose,Chart.next_uv _ _ |>.2] at hv
  exact beyond h (Nat.le_refl _) hv

theorem agrees.transpose {w h : Nat} (ha : agrees s f w h x y) (hb : Blank s f.next)
    (hW : W≤h+2) (hH : H≤w) :
    agrees s f.next W H (newX W y) (newY H x) := by
  intro p u v hu hv hU hV
  by_cases hk : 2≤u
  · have hu' : f.u p=v := by rw [Chart.next_uv _ _ |>.2] at hv;exact hv
    have hv' : f.v p=(↑(u-2):Int) := by rw [Chart.next_uv _ _ |>.1] at hu;omega
    obtain ⟨hc,hr⟩ := ha p v (u-2) hu' hv' hV (by omega)
    constructor
    · intro he
      rw [newX_bit he hV,decide_eq_true hk,Bool.true_and]
      exact hr (by omega)
    intro he
    rw [newY_bit hU he,decide_eq_true hk,Bool.true_and]
    exact hc (by omega)
  have hc := hb p (.inl (by omega))
  constructor
  · intro he;rw [newX_bit he hV,decide_eq_false hk,Bool.false_and];exact hc
  intro he;rw [newY_bit hU he,decide_eq_false hk,Bool.false_and];exact hc

/-- Next depth and projected columns and rows. -/
abbrev Sink := Nat → Nat → Nat → Bool

def produce (b : Batch) (W H fuel : Nat) (g : Sink) : Finish :=
  filterOut b fun e X Y M => cover fuel M fun bit =>
    g e (newX W (Nat.xor (Nat.div b.rows bit) Y)) (newY H (Nat.xor (Nat.div b.cols bit) X))

theorem transfer (h : Arc s j b.a) (hs : (chart s j b.a).positive=b.pos)
    (hw : 2≤b.W ∧ b.W%2=0 ∧ b.H%2=0) {D : Nat} (hd : depth s j b.a=D)
    (hl : Lane (run s j) (chart s j b.a) b i 0 0) (hm : m.testBit i=true)
    {fuel : Nat} {g : Sink} (hW : W≤b.H+2) (hH : H≤b.W)
    (hit : launch b (produce b W H fuel g) D m=true) :
    ∃ e X Y : Nat, depth s (j+duration b.a) (!b.a)=e ∧
      agrees (run s (j+duration b.a)) (chart s (j+duration b.a) (!b.a)) W H X Y ∧
      g e X Y=true := by
  obtain ⟨e,X,Y,M,hu,hs',hm',hc⟩ := guarded h hs hw hd hl hm hit
  have hz := cover_sound hc hm'
  rw [h.next_depth]
  refine ⟨e,newX W ((b.rows >>> i) ^^^ Y),newY H ((b.cols >>> i) ^^^ X),hu,?_,?_⟩
  · have hb := end_blank h
    rw [h.transpose] at hb ⊢
    exact hs'.same.transpose hb hW hH
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  exact hz

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.newX_bit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.newY_bit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.end_blank
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.agrees.transpose
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.transfer
