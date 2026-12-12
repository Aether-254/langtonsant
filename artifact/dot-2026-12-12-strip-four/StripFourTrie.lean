import LangtonsAnt

/-!
# Four-column strip: a return language

Collapse a horizontal step and the next vertical step into a row move.
Orient the row so the two possible vertical arrivals have offsets 0,2.
The new horizontal coordinate is then 1 or 3 unless the ant leaves
the strip. Encode every crossing of the cut below the row by one bit
(left or right half), and every crossing of the cut above it by the
opposite convention: the next row uses the reflected orientation.

The trie below is a finite certificate, not an assumption. The kernel
checks closure under every row color, every possible lower entry, and
every upper reply permitted by the same trie. It also checks that a
word and its opposite-side replies fit at most 21 crossings.
-/

namespace LangtonsAnt.StripFour

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

/-- A vertical heading (up = true), first cell in column 0 or 2. -/
def Row.right (r : Row) (up x : Bool) : Bool := up != if x then r.c else r.a

def Row.legal (r : Row) (up x : Bool) : Bool := x || r.right up x

def Row.edge (r : Row) (up x : Bool) : Bool := x && r.right up x

def Row.out (r : Row) (up x : Bool) : Bool :=
  r.right up x == if r.edge up x then r.d else r.b

def Row.next (r : Row) (up x : Bool) : Row :=
  let e := r.edge up x
  ⟨if x then r.a else !r.a, if e then r.b else !r.b,
   if x then !r.c else r.c, if e then !r.d else r.d⟩

inductive Place where
  | below
  | above
  | here (up x : Bool)

inductive Trie where
  | dead
  | fork (left right : Trie)

def Trie.live : Trie → Bool
  | .dead => false
  | .fork _ _ => true

def Trie.next : Trie → Bool → Trie
  | .dead,_ => .dead
  | .fork l r,b => if b then r else l

def Trie.accept (t : Trie) : List Bool → Bool
  | [] => t.live
  | b::bs => t.live && (t.next b).accept bs

namespace Return

private def n1 : Trie := .fork .dead .dead
private def n2 : Trie := .fork n1 n1
private def n3 : Trie := .fork .dead n2
private def n4 : Trie := .fork n1 n3
private def n5 : Trie := .fork n4 .dead
private def n6 : Trie := .fork n1 n5
private def n7 : Trie := .fork .dead n6
private def n8 : Trie := .fork n1 n7
private def n9 : Trie := .fork n8 .dead
private def n10 : Trie := .fork n6 .dead
private def n11 : Trie := .fork n10 n1
private def n12 : Trie := .fork .dead n11
private def n13 : Trie := .fork n9 n12
private def n14 : Trie := .fork n2 .dead
private def n15 : Trie := .fork n14 n1
private def n16 : Trie := .fork .dead n15
private def n17 : Trie := .fork n5 n16
private def n18 : Trie := .fork n17 .dead
private def n19 : Trie := .fork n1 n18
private def n20 : Trie := .fork n13 n19
private def n21 : Trie := .fork n1 n20
private def n22 : Trie := .fork n21 n17
private def n23 : Trie := .fork n13 .dead
private def n24 : Trie := .fork n1 n23
private def n25 : Trie := .fork n24 .dead
private def n26 : Trie := .fork n25 n23
private def n27 : Trie := .fork n26 n2
private def n28 : Trie := .fork n1 n27
private def n29 : Trie := .fork n26 n28
private def n30 : Trie := .fork n1 n29
private def n31 : Trie := .fork n30 n2
private def n32 : Trie := .fork n1 n31
private def n33 : Trie := .fork .dead n32
private def n34 : Trie := .fork n1 n33
private def n35 : Trie := .fork n34 .dead
private def n36 : Trie := .fork n32 .dead
private def n37 : Trie := .fork n10 n14
private def n38 : Trie := .fork .dead n37
private def n39 : Trie := .fork n9 n38
private def n40 : Trie := .fork n39 .dead
private def n41 : Trie := .fork n1 n40
private def n42 : Trie := .fork n41 .dead
private def n43 : Trie := .fork n1 n14
private def n44 : Trie := .fork .dead n43
private def n45 : Trie := .fork n1 n44
private def n46 : Trie := .fork n45 n6
private def n47 : Trie := .fork n1 n46
private def n48 : Trie := .fork n47 .dead
private def n49 : Trie := .fork n11 n11
private def n50 : Trie := .fork n48 n49
private def n51 : Trie := .fork n50 .dead
private def n52 : Trie := .fork n42 n51
private def n53 : Trie := .fork n52 n15
private def n54 : Trie := .fork n36 n53
private def n55 : Trie := .fork n26 n54
private def n56 : Trie := .fork n35 n55
private def n57 : Trie := .fork n19 n17
private def n58 : Trie := .fork .dead n4
private def n59 : Trie := .fork n1 n58
private def n60 : Trie := .fork n59 .dead
private def n61 : Trie := .fork n26 n15
private def n62 : Trie := .fork n5 n61
private def n63 : Trie := .fork n26 n62
private def n64 : Trie := .fork n60 n63
private def n65 : Trie := .fork n64 n2
private def n66 : Trie := .fork n57 n65
private def n67 : Trie := .fork n56 n66
private def n68 : Trie := .fork n22 n67
private def n69 : Trie := .fork n68 n17
private def n70 : Trie := .fork n45 .dead
private def n71 : Trie := .fork n1 n70
private def n72 : Trie := .fork n71 .dead
private def n73 : Trie := .fork n11 .dead
private def n74 : Trie := .fork n72 n73
private def n75 : Trie := .fork n74 .dead
private def n76 : Trie := .fork n10 n75
private def n77 : Trie := .fork .dead n76
private def n78 : Trie := .fork n9 n77
private def n79 : Trie := .fork n78 n32
private def n80 : Trie := .fork n1 n79
private def n81 : Trie := .fork n80 .dead
private def n82 : Trie := .fork n39 n6
private def n83 : Trie := .fork n1 n82
private def n84 : Trie := .fork n83 .dead
private def n85 : Trie := .fork n4 n6
private def n86 : Trie := .fork n1 n85
private def n87 : Trie := .fork n86 .dead
private def n88 : Trie := .fork n87 n12
private def n89 : Trie := .fork n88 n11
private def n90 : Trie := .fork n84 n89
private def n91 : Trie := .fork n90 n54
private def n92 : Trie := .fork n81 n91
private def n93 : Trie := .fork n66 n17
private def n94 : Trie := .fork n39 n4
private def n95 : Trie := .fork n1 n94
private def n96 : Trie := .fork n95 .dead
private def n97 : Trie := .fork n90 n62
private def n98 : Trie := .fork n96 n97
private def n99 : Trie := .fork n98 n15
private def n100 : Trie := .fork n93 n99
private def n101 : Trie := .fork n92 n100
private def n102 : Trie := .fork n69 n101
def root : Trie := n102

end Return

open Return

def audit : Nat → Trie → Trie → Row → Place → Bool
  | 0,_,u,_,_ => !u.live
  | n+1,l,u,r,q =>
    !u.live || (l.live && match q with
    | .below =>
      audit n (l.next false) u r (.here true false) &&
      audit n (l.next true) u r (.here true true)
    | .above =>
      audit n l (u.next true) r (.here false false) &&
      audit n l (u.next false) r (.here false true)
    | .here d x =>
      !r.legal d x || (if r.out d x then
        audit n l (u.next (!r.edge d x)) (r.next d x) .above
      else audit n (l.next (r.edge d x)) u (r.next d x) .below))

def joint : Nat → Trie → Trie → Bool
  | 0,l,u => !l.live || !u.live
  | n+1,l,u => !l.live || !u.live ||
      (joint n (l.next false) (u.next true) && joint n (l.next true) (u.next false))

set_option maxHeartbeats 8000000 in
theorem closed : ∀ a b c d : Bool, audit 60 root root ⟨a,b,c,d⟩ .below = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem compatible : ∀ b : Bool, joint 21 (root.next b) root = true := by
  decide +kernel

end LangtonsAnt.StripFour
