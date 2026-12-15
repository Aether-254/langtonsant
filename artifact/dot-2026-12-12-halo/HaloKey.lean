import LangtonsAnt

/-!
# Indexed boundary of a three-column flight

A site records the state just before a potential contact. The field
`f` is the remaining fuel *after* the impending turn. The two index
functions need no collision-free assumption: membership in the
selected bucket is itself checked when a card or a site is used.
-/

namespace LangtonsAnt.FreshPieces.Halo

structure Site where
  f : Nat
  c : Nat
  b : Nat
  u : Nat
  a : Nat
  z : Nat
  j : Nat
  d : Nat
  deriving BEq, ReflBEq, LawfulBEq

def siteCount : Nat → Nat
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 17
  | 5 => 23
  | 6 => 81
  | _ => 1

def cardCount : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 7
  | 5 => 31
  | 6 => 105
  | 7 => 223
  | 8 => 275
  | 9 => 499
  | 10 => 941
  | 11 => 613
  | _ => 1

def Site.idx (s : Site) := (s.b+3*(s.j-1)) % siteCount s.c

end LangtonsAnt.FreshPieces.Halo
