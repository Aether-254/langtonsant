import WickerParse
import WickerSwap

/-!
# Interchange certificates

A label, an offset, an interval length and two eight-bit records
suffice. Two derivations with the same mark admit both swaps.
-/
namespace LangtonsAnt.Pigment.Wicker
set_option maxHeartbeats 700000
variable {α : Type} {g : Grammar α} {xs ys : List Bool} {H : Nat}

structure Mark (α : Type) where
  label : Phrase α
  offset : Nat
  width : Nat
  front : List Bool
  back : List Bool

structure Selected (g : Grammar α) (H : Nat) (xs : List Bool) (m : Mark α) : Prop where
  known : m.label∈g.labels
  big : H<m.width
  small : m.width≤2*H
  fits : m.offset+m.width≤xs.length
  start : window xs m.offset=m.front
  stop : window xs (m.offset+m.width)=m.back
  inside : g.Parse m.label ((xs.drop m.offset).take m.width)
  outside : ∀ z, g.Parse m.label z →
    g.spells (xs.take m.offset ++ z ++ xs.drop (m.offset+m.width))

theorem select (h : g.spells xs) (k : 0<H) (l : H<xs.length) :
    ∃ m, Selected g H xs m := by
  obtain ⟨t,a,u,v,w,rfl,b,c,d,e⟩ := Grammar.selected h k l
  refine ⟨⟨t,u.length,v.length,window (u++v++w) u.length,
    window (u++v++w) (u.length+v.length)⟩,a,b,c,?_,rfl,rfl,?_,?_⟩
  · dsimp only;rw [List.length_append,List.length_append];omega
  · dsimp only
    rw [List.append_assoc,List.drop_left,List.take_append_length]
    exact d
  intro z p
  dsimp only
  rw [←List.length_append,List.drop_left,List.append_assoc u v w,List.take_append_length]
  exact (e z p).emit

namespace Selected
variable {m : Mark α}

theorem cross (a : Selected g H xs m) (b : Selected g H ys m) :
    g.spells (splice m.offset m.width xs ys) := a.outside _ b.inside

theorem boundary (a : Selected g H xs m) (b : Selected g H ys m) :
    Guards m.offset m.width xs ys :=
  ⟨a.start.trans b.start.symm,a.stop.trans b.stop.symm⟩

#print axioms select
#print axioms cross
#print axioms boundary
end Selected
end LangtonsAnt.Pigment.Wicker
