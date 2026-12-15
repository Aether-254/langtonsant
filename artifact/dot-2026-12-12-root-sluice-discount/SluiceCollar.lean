import SluiceCarrier

/-!
# West collars on the ORCHID bridges

At even key length, precede a bridge with a black query one
column west. At odd length at least three, precede it with two
queries there: either from below then east or from above then
east. The unused side of the ORCHID free region protects both
of these added sites. The second read identifies the collar
even after deleting the last read.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Bridge
open Pigment.Orchid (walk Free Admissible language count)

def leading (k : Nat) :=
  (language true true k).map (fun x => true::x)

def trail (b : Bool) (x : List Bool) := true::b::x
def gate (b : Bool) (k : Nat) := (language (!b) true k).map (trail b)
def both (k : Nat) := gate false k ++ gate true k

def price (k : Nat) (x : List Bool) := k+1+(if shade x.tail then 1 else 0)

variable {x : List Bool} {k : Nat} {b : Bool}

theorem west (h : Admissible true true x) :
    (walk (-1,0) .south (true::x)).Nodup := by
  obtain ⟨hd,hc⟩ := h (0,0)
  change ((-1,0)::walk (0,0) .east x).Nodup
  refine List.nodup_cons.mpr ⟨?_,hd⟩
  intro hm
  exact (by unfold Free; decide : ¬Free true true (0,0) (-1,0)) (hc _ hm)

theorem collar (h : Admissible (!b) true x) :
    ∃ p d, (walk p d (trail b x)).Nodup := by
  obtain ⟨hd,hc⟩ := h (0,0)
  cases b with
  | false =>
    refine ⟨(-1,-1),.east,?_⟩
    change ((-1,-1)::(-1,0)::walk (0,0) .east x).Nodup
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,hd⟩
    · rintro (he|hm)
      · exact (by decide : ((-1,-1) : Point)≠(-1,0)) he
      exact (by unfold Free; decide : ¬Free true true (0,0) (-1,-1)) (hc _ hm)
    · intro hm
      exact (by unfold Free; decide : ¬Free true true (0,0) (-1,0)) (hc _ hm)
  | true =>
    refine ⟨(-1,1),.west,?_⟩
    change ((-1,1)::(-1,0)::walk (0,0) .east x).Nodup
    rw [List.nodup_cons,List.nodup_cons,List.mem_cons]
    refine ⟨?_,?_,hd⟩
    · rintro (he|hm)
      · exact (by decide : ((-1,1) : Point)≠(-1,0)) he
      exact (by unfold Free; decide : ¬Free false true (0,0) (-1,1)) (hc _ hm)
    · intro hm
      exact (by unfold Free; decide : ¬Free false true (0,0) (-1,0)) (hc _ hm)

theorem even (hk : 0<k) : count true k ≤ (half (2*k) true).length := by
  have hd : (leading k).Nodup := by
    apply (Pigment.Orchid.unique _ _ _).map
    intro x y hn he
    exact hn (List.cons.inj he).2
  rw [←Pigment.Orchid.size true,←List.length_map (f:=fun x => true::x)]
  apply cards (c:=fun _ => k+1) (by omega) hd
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hl,hs⟩ := Pigment.Orchid.valid hx
  have hc := (Pigment.Orchid.balance hx).1
  exact ⟨by rw [List.length_cons,hl],rfl,by simp [hc],_,_,west hs⟩

theorem gate_unique (b : Bool) (k : Nat) : (gate b k).Nodup := by
  apply (Pigment.Orchid.unique _ _ _).map
  intro x y hn he
  exact hn (List.cons.inj (List.cons.inj he).2).2

theorem unique (k : Nat) : (both k).Nodup := by
  refine List.nodup_append.mpr ⟨gate_unique _ _,gate_unique _ _,?_⟩
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  cases he

theorem toll (hk : 0<k) (hx : x∈gate b k) :
    x.length=2*k+1+1 ∧ shade x=true ∧ x.count true=price k x.dropLast ∧
      ∃ p d, (walk p d x).Nodup := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨hl,hs⟩ := Pigment.Orchid.valid hy
  have hc := (Pigment.Orchid.balance hy).1
  have hn : y≠[] := by intro hh;rw [hh,List.length_nil] at hl;omega
  refine ⟨by simp [trail,hl],rfl,?_,collar hs⟩
  rw [trail,List.dropLast_cons_cons,List.dropLast_cons_of_ne_nil hn]
  cases b <;> simp [price,shade,hc]

theorem odd (hk : 0<k) : 2*count true k ≤ (half (2*k+1) true).length := by
  have hh : (both k).length=2*count true k := by
    simp only [both,gate,List.length_append,List.length_map,Pigment.Orchid.size,Nat.two_mul]
  rw [←hh]
  apply cards (c:=price k) (by omega) (unique k)
  intro y hy
  rcases List.mem_append.mp hy with h|h <;> exact toll hk h

theorem one : 1 ≤ (half 1 true).length := by
  have h := carrier (x:=[true,false]) (Nat.zero_lt_succ 0) rfl rfl
    (p:=(-1,0)) (d:=.south) (by decide)
  exact List.length_pos_of_mem h

end LangtonsAnt.BlackCountBound.Sluice.Bridge
