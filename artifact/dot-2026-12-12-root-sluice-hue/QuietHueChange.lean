import QuietLayers

/-!
# Hamming distance on a fixed hue class

Hue means the ordered pair of coordinate parities. In any four
consecutive transitions at most one queried point has a prescribed
hue. Hamming distance from time zero, restricted to a fixed
duplicate-free list of that hue, therefore satisfies Slow.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea
open RangePower.Root.Phase (hue)
open RangePower.Root.Duo.HueClock (congruent)

def Uniform (xs : List Point) := ∀ p∈xs, ∀ q∈xs, hue p=hue q

def changes (s : State) (xs : List Point) (m : Nat) :=
  xs.filter (fun p => decide (s.board p≠(run s m).board p))

def count (s : State) (xs : List Point) (m : Nat) := (changes s xs m).length

variable {s : State} {xs : List Point} {p q : Point} {i j a z : Nat}

theorem member :
    p∈changes s xs i ↔ p∈xs ∧ s.board p≠(run s i).board p := by
  simp [changes]

theorem contact (ha : a≤z) (h : (run s a).board p≠(run s z).board p) :
    ∃ i, a≤i ∧ i<z ∧ (run s i).pos=p := by
  apply Classical.byContradiction
  intro hn
  apply h
  have he := board_unchanged_of_avoids (run s a) p (z-a) (by
    intro i hi hp
    rw [←run_add] at hp
    exact hn ⟨a+i,by omega,by omega,hp⟩)
  rwa [←run_add,Nat.add_sub_of_le ha,eq_comm] at he

theorem phase (h : hue (run s i).pos=hue (run s j).pos) : i%4=j%4 := by
  rcases Nat.le_total i j with ht|ht
  · have hh : (j-i)%4=0 := by
      apply congruent (s:=run s i)
      rw [←run_add,Nat.add_sub_of_le ht,h]
    omega
  have hh : (i-j)%4=0 := by
    apply congruent (s:=run s j)
    rw [←run_add,Nat.add_sub_of_le ht,h]
  omega

theorem identity (ha : a≤z) (hz : z≤a+4) (hp : (run s a).board p≠(run s z).board p)
    (hq : (run s a).board q≠(run s z).board q) (he : hue p=hue q) : p=q := by
  obtain ⟨i,hi,ht,rfl⟩ := contact ha hp
  obtain ⟨j,hj,hu,rfl⟩ := contact ha hq
  have := phase he
  rw [show i=j by omega]

theorem changed (hp : p∈changes s xs i) (hn : p∉changes s xs j) :
    (run s i).board p≠(run s j).board p := by
  intro he
  have hb := member.mp hp
  exact hn (member.mpr ⟨hb.1,by rw [←he];exact hb.2⟩)

theorem at_most_one (hu : Uniform xs) (ha : i≤j+4) (hz : j≤i+4)
    (hp : p∈changes s xs i) (hn : p∉changes s xs j)
    (hq : q∈changes s xs i) (hm : q∉changes s xs j) : p=q := by
  have he := hu p (member.mp hp).1 q (member.mp hq).1
  rcases Nat.le_total i j with h|h
  · exact identity h hz (changed hp hn) (changed hq hm) he
  exact identity h ha (Ne.symm (changed hp hn)) (Ne.symm (changed hq hm)) he

theorem slow (s : State) (hd : xs.Nodup) (hu : Uniform xs) : Slow (count s xs) := by
  refine ⟨?_,?_⟩
  · simp [count,changes]
  intro i j ha hz
  have hi : (changes s xs i).Nodup := hd.filter _
  by_cases hp : ∃ p∈changes s xs i, p∉changes s xs j
  · obtain ⟨p,hp,hn⟩ := hp
    have hh : changes s xs i ⊆ p::changes s xs j := by
      intro q hq
      by_cases ht : q∈changes s xs j
      · exact List.mem_cons_of_mem _ ht
      exact List.mem_cons.mpr (Or.inl (at_most_one hu ha hz hq ht hp hn))
    exact hi.length_le_of_subset hh
  have hh : changes s xs i ⊆ changes s xs j := by
    intro p hm
    exact Classical.byContradiction (fun hn => hp ⟨p,hm,hn⟩)
  exact Nat.le_trans (hi.length_le_of_subset hh) (Nat.le_succ _)

end LangtonsAnt.BlackCountBound.Sluice.HueArea
