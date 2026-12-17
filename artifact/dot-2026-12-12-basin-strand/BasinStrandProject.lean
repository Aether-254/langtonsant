import BasinStrandLift

/-!
# Injecting a half-open peak window into the P phases

For m=k the right limit x+1+k is still *strict*. Two times
with a common phase but different copy numbers have horizontal
distance at least k, so the map remains injective at the endpoint.
-/
namespace LangtonsAnt.Basin.Strand
open Grid Gulf Pier Jetty Buoy Quay Marina Delta Estuary

variable {s : State} {q : Bool} {r c d x y X : Int} {P k m n i j b : Nat} {l : List Int}

theorem phase (h : March s q P k) (i : Nat) :
    (run s i).pos.1=(run s (i%P)).pos.1+↑((i/P)*k) ∧ rank s q i=rank s q (i%P) := by
  simpa only [Nat.mul_comm (i/P) P,Nat.div_add_mod] using h.shift (i/P) (i%P)

theorem distinct (h : March s q P k) (w : m≤k)
    (p : x+1≤(run s i).pos.1) (z : (run s i).pos.1<x+1+m)
    (p' : x+1≤(run s j).pos.1) (z' : (run s j).pos.1<x+1+m)
    (e : i%P=j%P) : i=j := by
  have a := (phase h i).1
  have b := (phase h j).1
  rw [e] at a
  have eq : i/P=j/P := by
    rcases Nat.lt_trichotomy (i/P) (j/P) with u|u|u
    · have v := Nat.mul_le_mul_right k (show i/P+1≤j/P from u)
      rw [Nat.succ_mul] at v
      omega
    · exact u
    · have v := Nat.mul_le_mul_right k (show j/P+1≤i/P from u)
      rw [Nat.succ_mul] at v
      omega
  have c := Nat.div_add_mod i P
  have d := Nat.div_add_mod j P
  rw [eq,e] at c
  exact c.symm.trans d

theorem projected (h : March s q P k) (w : m≤k)
    (e : x%(k:Int)=c%(k:Int))
    (g : Row s q (x+1) (r+2) m n) :
    n≤(bill s q P k r 1 c m).length := by
  obtain ⟨v,nd,rfl,u⟩ := g
  have a : (v.map fun i => i%P).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j hi hj ne eq
    exact ne (distinct h w (u i hi).1 (u i hi).2.1 (u j hj).1 (u j hj).2.1 eq)
  have b : (v.map fun i => i%P) ⊆ bill s q P k r 1 c m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨p,z,rank⟩ := u i hi
    obtain ⟨a,b⟩ := phase h i
    apply member.mpr
    refine ⟨Nat.mod_lt i h.length,by omega,?_⟩
    have l : slots k x m ((run s i).pos.1-1) := by
      unfold slots
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    unfold slots at l ⊢
    rw [a,Int.natCast_mul,show (run s (i%P)).pos.1+↑(i/P)*(k:Int)-1-x=
      ((run s (i%P)).pos.1-1-x)+↑(i/P)*(k:Int) by omega,
      Int.add_mul_emod_self_right,Int.sub_emod _ x,e,←Int.sub_emod] at l
    exact l
  simpa only [List.length_map] using a.length_le_of_subset b

theorem full_projection (h : March s q P k)
    (g : Row s q (x+1) (r+2) k n) :
    n≤(phases s q P (r+2) 0).length := by
  have := projected h (Nat.le_refl k) (c:=x) rfl g
  simpa only [block_filter _ _ _ h.speed,Int.mul_one] using this

end LangtonsAnt.Basin.Strand
