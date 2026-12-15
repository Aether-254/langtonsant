import FrayBalance
import WickerPool

/-!
# Factor interchange with exactly the original mark deck

The two margin counters are determined by the visible length,
offset and width. The number of hidden letters need not be encoded.
-/
namespace LangtonsAnt.Pigment.Wicker.Fray
open Grammar
set_option maxHeartbeats 700000
variable {α : Type} {g : Grammar α} {m : Mark α}
  {xs ys : List Bool} {H N : Nat}

structure Kept (g : Grammar α) (H : Nat) (xs : List Bool) (m : Mark α) : Prop where
  known : m.label∈g.labels
  big : H<m.width
  small : m.width≤2*H
  fits : m.offset+m.width≤xs.length
  start : window xs m.offset=m.front
  stop : window xs (m.offset+m.width)=m.back
  inside : Clip g m.label m.offset (xs.length-(m.offset+m.width))
    ((xs.drop m.offset).take m.width)
  outside : ∀ z, Clip g m.label m.offset (xs.length-(m.offset+m.width)) z →
    Factor g.spells (xs.take m.offset ++ z ++ xs.drop (m.offset+m.width))

theorem chooseMark (h : Factor g.spells xs) (k : 0<H) (l : H<xs.length) :
    ∃ m, Kept g H xs m := by
  obtain ⟨t,a,u,v,w,rfl,b,c,d,e⟩ := clipped h k l
  refine ⟨⟨t,u.length,v.length,window (u++v++w) u.length,
    window (u++v++w) (u.length+v.length)⟩,a,b,c,?_,rfl,rfl,?_,?_⟩
  · dsimp only;rw [List.length_append,List.length_append];omega
  · dsimp only
    rw [List.length_append,List.length_append,Nat.add_sub_cancel_left,
      List.append_assoc,List.drop_left,List.take_append_length]
    simpa using d
  intro z p
  dsimp only at p ⊢
  rw [List.length_append,List.length_append,Nat.add_sub_cancel_left] at p
  rw [←List.length_append,List.drop_left,List.append_assoc u v w,List.take_append_length]
  obtain ⟨f,s,_,_,q⟩ := e z (by simpa using p)
  exact ⟨f,s,q.emit⟩

namespace Kept

theorem cross (a : Kept g H xs m) (b : Kept g H ys m) (e : xs.length=ys.length) :
    Factor g.spells (splice m.offset m.width xs ys) := by
  apply a.outside
  rw [e]
  exact b.inside

theorem boundary (a : Kept g H xs m) (b : Kept g H ys m) :
    Guards m.offset m.width xs ys :=
  ⟨a.start.trans b.start.symm,a.stop.trans b.stop.symm⟩

theorem counted (a : Kept g H xs m) (e : xs.length=N) : m∈deck g N := by
  have h := a.fits
  have u : m.front∈binary 8 := binary_mem.mpr (by rw [←a.start,window_length])
  have v : m.back∈binary 8 := binary_mem.mpr (by rw [←a.stop,window_length])
  exact List.mem_map.mpr ⟨(m.label,(m.offset,m.width),m.front,m.back),
    combo_mem a.known (combo_mem (combo_mem
      (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega))) (combo_mem u v)),rfl⟩

#print axioms chooseMark
#print axioms cross
#print axioms boundary
#print axioms counted
end Kept
end LangtonsAnt.Pigment.Wicker.Fray
