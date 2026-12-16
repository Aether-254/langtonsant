import ArcCheck

/-!
At the original cut (q = 2), only the columns strictly east of it have
a 13-level roof. A leading pair may step north above level 12. It must
then go west, having toggled just bit 12 of the recorded column. Once
the cut moves right (q = 1) the ordinary pair checker suffices.
-/
namespace LangtonsAnt.Twelve.Energy.Cove
open WidthTen (pull)

/- A north overhang toggles only one recorded bit. Unlike a complete
pair it need not preserve column parity. Store bit 12 explicitly. -/
def fullLane (d : Nat) (dict : Nat → Slot) (code : Nat) : Nat :=
  if code = 0 then 0 else
  let j := code/2
  let x := (dict (j/d)).get (j%d)
  (spread (x % 2^2048) ||| (spread (x >>> 2048) <<< 4096)) <<< (code%2)

def fullRow (w d : Nat) (table : Nat → Block) (dict : Nat → Slot) (i : Nat) : Item :=
  let b := table (i/w)
  let j := i%w
  let rd := fullLane d dict
  ⟨b.z.get j,b.q.get j,rd (b.low.get j),rd (b.mid.get j),rd (b.top.get j),
    ⟨rd (b.w.get j),rd (b.e2.get j),rd (b.e4.get j),rd (b.e6.get j),
    rd (b.e8.get j),rd (b.e10.get j),rd (b.e12.get j)⟩⟩

example : fullLane 2 (fun _ => ⟨2049, (1 + 2^2048) <<< 2049⟩) 2 =
    1 + 2^4096 := by decide +kernel

def high (S T : Nat) (u : Bool) :=
  let M := S &&& guardBits 12 u
  M &&& pull 12 u T == M

def left (r : Item) : Bool :=
  leftCheck r && (r.q != 2 || high (inputs r (tailSig r.z) 12) r.top true)

def accept (k : Nat) (r t : Item) (e : Int) (d : Nat) : Bool :=
  let S := r.l.east e
  if S = 0 then true
  else if d = 15 then !gate r.z e.toNat
  else match Brink.launch false r.q k r.z e with
  | .wall | .seed => true
  | .timeout => Arc.retry false r e
  | .west u y =>
    decide (t.q+d = r.q) &&
      if d = 0 then
        u == t.z && transfer S t y .west && (t.q != 2 || y != 12 || high S t.top false)
      else
        let b := u >>> (13*(d-1))
        (b >>> 13 == t.z) && (t.west (dropped d y)).testBit (b % 8192)

def review (k n : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) (i : Nat) : Bool :=
  let r := rows i
  decide (0 < r.q ∧ r.q ≤ 2) && left r && ports.all (fun e =>
    let h := target i e
    decide (h / 16 < n) && accept k r (rows (h/16)) e (h%16))

def Closed (n k : Nat) (rows : Nat → Item) (target : Nat → Int → Nat) : Prop :=
  Span (review k n rows target) 0 n

theorem Closed.row {n k i : Nat} {rows : Nat → Item} {target : Nat → Int → Nat}
    (h : Closed n k rows target) (hi : i<n) :
    ((0 < (rows i).q ∧ (rows i).q ≤ 2) ∧ left (rows i) = true) ∧
      ∀ e ∈ ports, target i e / 16 < n ∧
        accept k (rows i) (rows (target i e / 16)) e (target i e % 16) = true := by
  simpa only [review,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using
    h i (Nat.zero_le _) hi

#print axioms Closed.row
end LangtonsAnt.Twelve.Energy.Cove
