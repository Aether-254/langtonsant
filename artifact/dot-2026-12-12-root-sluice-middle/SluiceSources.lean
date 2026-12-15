import SluiceInterior

/-!
# A disjoint source family

For any open black-initial key x, the reverse-complement of
its terminal crop is x.tail ++ [true]. If x also starts with
a second black read, this is a black-initial source, whereas
every terminal hole is white-initial.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Pigment.Prism (tree)

def start (x : List Bool) := reverseBits (crop x)

variable {W : Nat} {x y : List Bool} {D : List (List Bool)}

theorem start_shape (h : x∈half W true) : start x=x.tail++[true] := by
  have hh := congrArg reverseBits (recover h)
  rw [twice] at hh
  obtain ⟨_,he⟩ := half_iff.mp h
  cases x with
  | nil => contradiction
  | cons b bs =>
    change b=true at he
    subst b
    rw [reverseBits,List.reverse_append,List.map_append] at hh
    exact (List.cons.inj hh).2

theorem terminal_white (h : x∈holes W) : shade x=false := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have he := recover hy
  have hn := (half_iff.mp hy).2
  cases y with
  | nil => contradiction
  | cons b bs =>
    unfold crop reverseBits
    rw [List.cons_append,List.reverse_cons,List.map_append,List.map_singleton,
      List.dropLast_concat,List.reverse_append]
    rfl

theorem source (hW : 0<W) (h : x∈half W true) (hb : shade (start x)=true) :
    start x∈margin W := by
  have hc : crop x∈holes W := List.mem_map.mpr ⟨_,h,rfl⟩
  refine margin_iff.mpr ⟨keep_iff.mpr ⟨?_,?_⟩,?_⟩
  · cases W with
    | zero => contradiction
    | succ W => exact reverse_word (holes_subset _ hc)
  · intro ht
    rw [terminal_white ht] at hb
    contradiction
  · rwa [start,twice]

theorem start_inj (hx : x∈half W true) (hy : y∈half W true) (he : start x=start y) :
    x=y := by
  exact separate hx hy (by simpa only [start,twice] using congrArg reverseBits he)

theorem many (hW : 0<W) (hn : D.Nodup)
    (h : ∀ x∈D, x∈half W true ∧ shade (start x)=true) :
    D.length≤(margin W).length := by
  have hd : (D.map start).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hn
    intro x y hx hy he hx'
    exact he (start_inj (h x hx).1 (h y hy).1 hx')
  have hs : D.map start ⊆ margin W := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact source hW (h x hx).1 (h x hx).2
  simpa only [List.length_map] using hd.length_le_of_subset hs

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
