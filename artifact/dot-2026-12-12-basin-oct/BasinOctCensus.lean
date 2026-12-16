import BasinOctScene
import BasinLoans

/-!
# How many query sites does one footprint mask certify?

The mask records positive information only. Each set bit in a
queried column names a distinct actual site from the prefix ending
just before N. Reentry, travel, and return may only add such bits.
The first column is counted separately from its known number of
distinct heights, not from any bit in the replay.
-/
namespace LangtonsAnt.Basin.Oct

/-- Sixteen 3-bit entries recording the weights of four-bit strings. -/
def nibble (n : Nat) : Nat := (0x8da691691448 >>> (3*(n%16))) % 8

def octet (n : Nat) := nibble n + nibble (n >>> 4)

def stripe (n : Nat) := octet n + octet (n >>> 8)

def census (u : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => census u j + stripe (u >>> (16*j))

theorem nibble_eq (n : Nat) : nibble n=(List.range 4).countP n.testBit := by
  have ht : ∀ j : Fin 16, nibble j.val=(List.range 4).countP j.val.testBit :=
    by decide +kernel
  have hw := ht ⟨n%16,Nat.mod_lt _ (by decide)⟩
  dsimp only at hw
  have he : nibble (n%16)=nibble n := by simp [nibble]
  rw [he] at hw
  rw [hw,show 16=2^4 by rfl]
  apply List.countP_congr
  intro j hj
  have := List.mem_range.mp hj
  rw [Nat.testBit_mod_two_pow,decide_eq_true this,Bool.true_and]

theorem join_digits (n w : Nat) :
    (List.range w).countP n.testBit+(List.range w).countP (n >>> w).testBit =
      (List.range (w+w)).countP n.testBit := by
  rw [List.range_add,List.countP_append,List.countP_map]
  apply congrArg (Nat.add _)
  apply List.countP_congr
  intro i _
  simp

theorem octet_eq (n : Nat) : octet n=(List.range 8).countP n.testBit := by
  rw [octet,nibble_eq,nibble_eq]
  exact join_digits n 4

theorem stripe_eq (n : Nat) : stripe n=(List.range 16).countP n.testBit := by
  rw [stripe,octet_eq,octet_eq]
  exact join_digits n 8

def Paid (s : State) (N : Nat) (X Y : Int) (u : Nat) :=
  ∀ p, room p → u.testBit (cell p)=true → Hit s N (X+p.1) (Y+p.2)

def Earns (L : List Point) (X : Int) :=
  ∃ n : Nat, 1≤n ∧ n≤8 ∧ 8*n≤amount L X n

variable {s : State} {X Y : Int} {N t j k u r : Nat} {L : List Point}
  {p : Point} {b : Board} {d : Direction}

theorem Paid.onward (h : Paid s N X Y u) (hh : Log s N X Y t p d b)
    (ht : t<N) (hp : room p) : Paid s N X Y (u ||| 2^cell p) := by
  intro q hq hw
  rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq,cell_eq hp hq] at hw
  rcases hw with h'|rfl
  · exact h q hq h'
  · exact ⟨t,ht,hh.here⟩

theorem Paid.count (h : Paid s N X Y u) (hL : Covers s N L) (hj : j<7) :
    stripe (u >>> (16*j))≤bill L (X+(j+1:Int)) := by
  rw [stripe_eq,List.countP_eq_length_filter]
  let ys := (List.range 16).filter (u >>> (16*j)).testBit
  let g := fun i : Nat => Y+((i:Int)-3)
  change ys.length≤_
  rw [←List.length_map (f:=g)]
  apply at_least
  · apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range.filter _).imp
    intro i k hk hg
    unfold g at hg
    omega
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hi,hb⟩ := List.mem_filter.mp hi
  have hh := List.mem_range.mp hi
  rw [Nat.testBit_shiftRight] at hb
  let p : Point := ((j:Int)+1,(i:Int)-3)
  have hp : room p := by simp only [room,p];omega
  have hc : cell p=16*j+i := by
    simp only [cell,p];split <;> omega
  obtain ⟨t,ht,he⟩ := h p hp (by rwa [hc])
  exact he ▸ hL t ht

theorem Paid.amount (h : Paid s N X Y u) (hL : Covers s N L) (hj : j≤7) :
    bill L X+census u j≤Basin.amount L X (j+1) := by
  induction j with
  | zero =>
    rw [next_amount];simp [census]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := h.count hL (j:=j) (by omega)
    rw [next_amount,Int.natCast_succ,census]
    omega

theorem Paid.earns (h : Paid s N X Y u) (hL : Covers s N L)
    (hj : j≤7) (hr : r≤bill L X) (hc : 8*(j+1)≤r+census u j) : Earns L X := by
  have := h.amount hL hj
  exact ⟨j+1,by omega,by omega,by omega⟩

end LangtonsAnt.Basin.Oct
