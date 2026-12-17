import BasinCatchmentHalo

/-!
# Projection of a fence onto a cyclic set of phases

At rank r+3 the fence shifts one column to the east; using
that column minus one makes every projected interval [x,x+m].
When m<k the width m+1 is at most k, including the endpoint.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def address (s : State) (q : Bool) (r : Int) (i : Nat) :=
  (run s i).pos.1-(if rank s q i=r+3 then 1 else 0)

def allocation (s : State) (q : Bool) (P k : Nat) (r c : Int) (m : Nat) :=
  (phases s q P r 3).filter fun i => decide (((address s q r i-c)%(k:Int))<↑(m+1))

theorem assigned :
    i∈allocation s q P k r c m ↔ i∈phases s q P r 3 ∧
      slots k c (m+1) (address s q r i) := by
  simp only [allocation,List.mem_filter,decide_eq_true_eq,slots]

theorem frame (u : Fence s q x (x+m) r i) :
    x≤address s q r i ∧ address s q r i≤x+m ∧ r≤rank s q i ∧ rank s q i≤r+3 := by
  unfold Fence at u
  unfold address
  split <;> omega

theorem congruent (h : March s q P k) (i : Nat) :
    address s q r i%(k:Int)=address s q r (i%P)%(k:Int) := by
  have p := Strand.phase h i
  unfold address
  rw [p.1,p.2,Int.sub_emod,Int.natCast_mul,Int.add_mul_emod_self_right,←Int.sub_emod]

theorem member (h : March s q P k) (e : x%(k:Int)=c%(k:Int))
    (w : m<k) (u : Fence s q x (x+m) r i) :
    i%P∈allocation s q P k r c m := by
  have p := Strand.phase h i
  obtain ⟨l,t,a,b⟩ := frame u
  refine assigned.mpr ⟨Delta.mem.mpr ⟨Nat.mod_lt i h.length,by omega,by omega⟩,?_⟩
  have g := (Strand.window (address s q r (i%P)) x (m:=m+1) (by omega) h.speed).mpr
    ⟨address s q r i,l,by omega,congruent h i⟩
  unfold slots at g ⊢
  rw [Int.sub_emod,e,←Int.sub_emod] at g
  exact g

theorem inject (h : March s q P k) (w : m<k)
    (u : Fence s q x (x+m) r i) (v : Fence s q x (x+m) r j)
    (e : i%P=j%P) : i=j := by
  have p := (Strand.phase h i).2
  have t := (Strand.phase h j).2
  rw [e] at p
  unfold Fence at u v
  by_cases a : rank s q i=r+3
  · exact Strand.distinct h (x:=x) (m:=m+1) (by omega)
      (by omega) (by omega) (by omega) (by omega) e
  exact Strand.distinct h (x:=x-1) (m:=m+1) (by omega)
    (by omega) (by omega) (by omega) (by omega) e

theorem projection (h : March s q P k) (e : x%(k:Int)=c%(k:Int)) (w : m<k)
    (u : Credit n (Fence s q x (x+m) r)) :
    n≤(allocation s q P k r c m).length := by
  obtain ⟨v,nd,rfl,g⟩ := u
  have a : (v.map fun i => i%P).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {i j} p t ne eq =>
      ne (inject h w (g i p) (g j t) eq)) nd
  have b : (v.map fun i => i%P) ⊆ allocation s q P k r c m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact member h e w (g i hi)
  simpa only [List.length_map] using a.length_le_of_subset b

end LangtonsAnt.Basin.Catchment
