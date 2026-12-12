import SevenMachine

/-!
# Thirteen completed seventh-launch replays

These are exactly the ticket list consumed by the seven-launch checker.
The 32-column bank pads the low eight columns with zeroes. All later
east readings and a rotated width-ten seed are tested inside the bank;
the semantics will also enforce whiteness beyond it.
-/

namespace LangtonsAnt.FreshPieces.Seven.Rendezvous

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => (a % 2^8) ||| (spread n (a >>> 8) <<< 32)

def index (p : Point) : Nat := 32*(p.2+32).toNat+p.1.toNat

def frame (p : Point) : Prop := 0≤p.1 ∧ p.1<32 ∧ -32≤p.2

def tint (b : Nat) (p : Point) : Bool :=
  if 0≤p.1 ∧ p.1<32 ∧ -32≤p.2 then b.testBit (index p) else false

def canon : Nat := 0x300780b41bc2a865a

def target (b : Nat) (p : Point) (d : Direction) : Bool :=
  decide (d=.north ∧ 8≤p.1) &&
    (List.range 32).all fun i =>
      (List.range 11).all fun j =>
        tint b (p.1+(i:Int)+2-j,p.2+(i:Int)) == canon.testBit (11*i+j)

def follow : Nat → Nat → Point → Direction → Bool
  | 0, b, p, d => target b p d
  | f+1, b, p, d =>
    if p.1<0 then true else
    decide (p.1<18 ∧ -32≤p.2) &&
      let e := turn (b.testBit (index p)) d
      follow f (b ^^^ 2^index p) (move p e) e

def duration (a : Nat) (y : Int) : Nat :=
  if 6≤y then 205
  else if a=0x3060b4f055c800d895a7533704020100000000000000000000000000000000000000000000000000
  then 323 else 1280

def accepts (t : Nat × Int) : Bool :=
  decide (t.1 < 2^512) && follow (duration t.1 t.2) (spread 64 t.1) (8,t.2) .east

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem checked : tickets.all accepts = true := by
  change (tickets.take 6 ++ (tickets.drop 6).take 3 ++ tickets.drop 9).all accepts = true
  rw [List.all_append,List.all_append,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,by decide +kernel⟩,by decide +kernel⟩

#print axioms checked
end LangtonsAnt.FreshPieces.Seven.Rendezvous
