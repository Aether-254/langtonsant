import WallCheck

/-!
A sloping entrance to a thirteen-level strip. Only actual wall hits
depend on the reach: a successful replay may go farther, but it must
then return or match the entire remaining half-strip of a seed.
-/
namespace LangtonsAnt.Oblique.Ramp
open WidthTen

structure Profile where
  dark : Bool
  lip : Nat
  reach : Nat

def east : Profile := ⟨false, 5, 9⟩
def south : Profile := ⟨true, 4, 10⟩

def roof (p : Profile) (x : Nat) :=
  if x < p.lip then 11 else if x == p.lip then 12 else 13

def outside (p : Profile) (x h : Nat) := h == 0 || decide (roof p x < h)

def stop (p : Profile) (x : Nat) : Outcome :=
  if x ≤ p.reach then .wall else .timeout

/-- Whole suffixes, packed in 13-bit columns with the leftmost column low.
The two extra variants differ only on sites left behind by the first period. -/
def signature (o : Bool) (h z : Nat) : Bool :=
  if o then
    (h == 8 && (z == 0x3301f20b1c69f || z == 0x3301f20b1de9f)) ||
    (h == 10 && z == 0xcc07c82c71a7c)
  else h == 3 && (z == 0xc007802d01bc0aa065a || z == 0xc007802d01bc0aa1e5a)

def hit (o : Bool) (b x h : Nat) (e : Bool) :=
  e && signature o h (b >>> (13*(x-1)))

def replay (p : Profile) : Nat → Nat → Nat → Nat → Bool → Outcome
  | k,b,x,h,e =>
    if outside p x h then stop p x
    else if x == 0 then .west b ((h:Int)-1)
    else if hit p.dark b x h e then .seed
    else match k with
    | 0 => .timeout
    | k+1 =>
      let a := 13*(x-1)
      let i := a+h-1
      let u := Wall.upBit p.dark (b.testBit i) e
      let m := Mirror.shift h u
      if outside p x m then stop p x
      else
        let j := a+m-1
        let r := Wall.outBit p.dark (b.testBit j) u
        replay p k (b ^^^ (1 <<< i) ^^^ (1 <<< j)) (Mirror.shift x r) (Mirror.shift m r) r

def offset (o : Bool) : Int := if o then 1 else 0

def initial (o : Bool) : Nat := if o then 2047 else 0

def pass (o : Bool) (S : Nat) (L : Lanes) (y : Int) (d : Direction) : Bool :=
  if o then Mirror.pass S L y d else transfer S L y d

def left (o : Bool) (r : Row) : Bool :=
  r.l.w == 0 || launches.all (fun y => pass o r.l.w r.l (y-offset o) .east)

def right (p : Profile) (k : Nat) (r t : Row) (y : Int) : Bool :=
  if r.l.east y = 0 then true
  else match replay p k r.z 1 (Wall.start p.dark y.toNat) true with
  | .wall | .seed => true
  | .timeout => false
  | .west z' h => z' == t.z && pass p.dark (r.l.east y) t.l h .west

structure Table (p : Profile) (D : Row → Prop) : Prop where
  start : ∃ r, D r ∧ r.z = 0 ∧ r.l.w.testBit (initial p.dark) = true
  inwards : ∀ r, D r → left p.dark r = true
  outwards : ∀ r, D r → ∀ y ∈ launches, ∃ k t, D t ∧ right p k r t y = true

def checkRow (p : Profile) (n k : Nat) (rows : Nat → Row)
    (target : Nat → Int → Nat) (i : Nat) : Bool :=
  left p.dark (rows i) && launches.all (fun y =>
    decide (target i y < n) && right p k (rows i) (rows (target i y)) y)

def checkRange (test : Nat → Bool) (first count : Nat) : Bool :=
  (List.range count).all fun j => test (first+j)

theorem span {test : Nat → Bool} {first count : Nat}
    (hc : checkRange test first count = true) :
    BlockSpan (fun i => test i = true) first (first+count) := by
  simp only [checkRange,List.all_eq_true,List.mem_range] at hc
  intro i hi hu
  exact (show first+(i-first) = i by omega) ▸ hc (i-first) (by omega)

theorem certify {p : Profile} {n k : Nat} {rows : Nat → Row} {target : Nat → Int → Nat}
    (hn : 0 < n) (hz : (rows 0).z = 0)
    (h0 : (rows 0).l.w.testBit (initial p.dark) = true)
    (hc : BlockSpan (fun i => checkRow p n k rows target i = true) 0 n) :
    Table p (RowAt rows n) := by
  refine ⟨⟨rows 0,⟨0,hn,rfl⟩,hz,h0⟩,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact (Bool.and_eq_true _ _ |>.mp (hc i (Nat.zero_le _) hi)).1
  · rintro _ ⟨i,hi,rfl⟩ y hy
    have he := hc i (Nat.zero_le _) hi
    simp only [checkRow,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at he
    obtain ⟨hj,hr⟩ := he.2 y hy
    exact ⟨k,rows (target i y),⟨_,hj,rfl⟩,hr⟩

#print axioms certify
end LangtonsAnt.Oblique.Ramp
