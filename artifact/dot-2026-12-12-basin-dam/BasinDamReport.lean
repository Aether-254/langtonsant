import BasinDamSplit

/-!
# A partial list of low contacts pays for its own runs

The output counts only selected starts. For a slab of W columns,
N listed hits and R starts we have N+R≤W+1, and the fence has
an even number C of distinct credited query times with
8N≤C, 28N≤3C+8R and thus 36N≤3C+8(W+1).
-/
namespace LangtonsAnt.Basin.Dam
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

def count (W N : Nat) : Nat := 2 * max (4*N) ((18*N + 2 - 4*(W+1))/3)

variable {s : State} {q : Bool} {A B r : Int} {l : List Int} {L H : Nat}

theorem starts (w : Rim s q A B r) (u : Listed s q A B r l) :
    ∃ d : List Int, ∃ k : Nat, d.Nodup ∧
      (∀ t, t∈d ↔ t∈l ∧ t-1∉l) ∧
      d.length≤l.length ∧ l.length+d.length≤(B-A).toNat+1 ∧
      8*l.length ≤ 2*k ∧ 28*l.length ≤ 3*(2*k)+8*d.length ∧
      36*l.length ≤ 3*(2*k)+8*((B-A).toNat+1) ∧
      Credit (2*k) (Fence s q A B r) := by
  let P := fun t => t∈l
  have gap : ¬P (A-1) := by
    intro h
    have := u.2 _ h
    omega
  obtain ⟨hits,d,k,p,v,e,f,g,t⟩ := account w gap (fun i h => (u.2 i h).2.2)
  have ab : l ⊆ hits := fun i h => (p.2 i).mpr ⟨(u.2 i h).1,(u.2 i h).2.1,h⟩
  have ba : hits ⊆ l := fun i h => ((p.2 i).mp h).2.2
  have card : l.length=hits.length :=
    Nat.le_antisymm (u.1.length_le_of_subset ab) (p.1.length_le_of_subset ba)
  have sub : d ⊆ l := fun i h => ((v.2 i).mp h).2.2.1
  refine ⟨d,k,v.1,?_,v.1.length_le_of_subset sub,by omega,by omega,by omega,by omega,t⟩
  intro i
  rw [v.2]
  exact ⟨fun h => h.2.2,fun h => ⟨(u.2 i h.1).1,(u.2 i h.1).2.1,h⟩⟩

theorem comparison (W N : Nat) :
    8*N≤count W N ∧ 36*N≤3*count W N+8*(W+1) := by
  unfold count
  omega

theorem rate (w : Rim s q A B r) (u : Listed s q A B r l) :
    Credit (count (B-A).toNat l.length) (Fence s q A B r) := by
  obtain ⟨_,k,_,_,_,_,p,_,v,c⟩ := starts w u
  exact Cove.cut c (by unfold count;omega)

theorem window (w : Rim s q A B r) (u : Listed s q A B r l)
    (within : ∀ i, Fence s q A B r i → L≤i ∧ i<H) :
    count (B-A).toNat l.length ≤ H-L ∧ 8*l.length≤H-L ∧
      36*l.length≤3*(H-L)+8*((B-A).toNat+1) := by
  have := comparison (B-A).toNat l.length
  by_cases p : 0<count (B-A).toNat l.length
  · obtain ⟨i,j,h,g,e⟩ := (rate w u).span p
    have := within i h
    have := within j g
    omega
  omega

end LangtonsAnt.Basin.Dam
