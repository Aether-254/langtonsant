import BasinPair

/-! The only six-height alternative is a contiguous block. -/
namespace LangtonsAnt.Basin

def small0 : List Nat := [0x0,0x1008000000,0x403008000000]

theorem moated0 : Compatible small0 0 = true := by decide +kernel

def small1 : List Nat := [0x0,0x8040000,0x201000000000,0x2018040000,0x201008040000,
  0x203018040000,0x200000040000,0x202010040000]

theorem moated1 : Compatible small1 1 = true := by decide +kernel

theorem block {s : State} {N : Nat} {X : Int}
    (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hm : ¬Many s N X 7) : ∃ L, Band s N X L 5 := by
  rcases islands_or_band hs hc he hm with h|⟨Y,r,ho,hi⟩
  · exact h
  exfalso
  rcases show (axisParity s-X-Y-1)%2=0 ∨ (axisParity s-X-Y-1)%2=1 by omega with h|h
  · exact moated (bank:=small0) hs hc he ho hi (by rw [h]; exact moated0)
  · exact moated (bank:=small1) hs hc he ho hi (by rw [h]; exact moated1)

end LangtonsAnt.Basin
