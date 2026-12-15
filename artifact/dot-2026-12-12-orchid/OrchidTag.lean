import OrchidBare

/-!
# Prefix-free turn markers

Each pair makes one vertical and then one horizontal move. In
a fixed entry sign the ordinary tiles are opposite-bit pairs.
Each longer marker starts with an equal-bit pair. In horizontal
letters their patterns are WEE, WEWEE and WWEEE.
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 0

inductive Tag where
  | straight
  | switch
  | sweep
  | sway
  | dip
  deriving DecidableEq, Repr

def Tag.pairs : Tag → Nat
  | .straight | .switch => 1
  | .sweep => 3
  | .sway | .dip => 5

def Tag.glyph (t : Tag) (u : Bool) : List Bool :=
  match t with
  | .straight => [u,!u]
  | .switch => [!u,u]
  | .sweep => [u,u,!u,!u,u,!u]
  | .sway => [u,u,!u,!u,u,u,!u,!u,u,!u]
  | .dip => [u,u,!u,u,!u,!u,u,!u,u,!u]

def Tag.next (t : Tag) (u : Bool) : Bool := if t=.switch then !u else u

def Tag.high (t : Tag) : Bool := decide (t≠.switch)

def Tag.allowed (t : Tag) (d : Bool) := t=.dip → d=true

theorem Tag.positive (t : Tag) : 0<t.pairs := by
  cases t <;> decide

theorem Tag.length (t : Tag) (u : Bool) : (t.glyph u).length=2*t.pairs := by
  cases t <;> rfl

theorem Tag.decode {a b : Tag} {u : Bool} {xs ys : List Bool}
    (h : a.glyph u++xs=b.glyph u++ys) : a=b ∧ xs=ys := by
  cases a <;> cases b <;> cases u <;> simp [glyph] at h ⊢ <;> exact h

theorem Tag.prefix_free {a b : Tag} {u : Bool}
    (p : (a.glyph u).IsPrefix (b.glyph u)) : a=b := by
  obtain ⟨zs,h⟩ := p
  exact (decode (u:=u) (xs:=zs) (ys:=[]) (by rwa [List.append_nil])).1

theorem straight (u d : Bool) : Bridge u d u true (Tag.straight.glyph u) := by
  rintro ⟨x,y⟩
  cases u <;> cases d <;>
    simp [Tag.glyph,walk,exit,turn,move,Direction.right,Direction.left,Free] <;>
    (repeat' first | apply And.intro | (intro) | omega)

theorem reverse (u d : Bool) : Bridge u d (!u) false (Tag.switch.glyph u) := by
  rintro ⟨x,y⟩
  cases u <;> cases d <;>
    simp [Tag.glyph,walk,exit,turn,move,Direction.right,Direction.left,Free] <;>
    (repeat' first | apply And.intro | (intro) | omega)

#print axioms Tag.decode
#print axioms Tag.prefix_free
#print axioms straight
#print axioms reverse
end LangtonsAnt.Pigment.Orchid
