import QuietRankUnion

/-!
# A one-step law for the true difference count of a hue

A query toggles membership in the difference set relative to
the reference at zero. Thus a hue's real count rises exactly
when the queried site is absent from the current difference
set, regardless of its reference color.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankFive
open RangePower.Root.Phase (Hue hue part)
open RankUnion (mass)
open XorArea (support support_mem)
noncomputable section

def tone (s : State) (a : Nat) := hue (run s a).pos

variable {s : State} {a : Nat} {p : Point} {C : Hue} {xs ys : List Point}

theorem remove (hd : xs.Nodup) (hu : ys.Nodup) (hp : p∈xs) (hn : p∉ys)
    (he : ∀ q, q≠p → (q∈xs ↔ q∈ys)) : xs.length=ys.length+1 := by
  have ht := List.nodup_cons.mpr ⟨hn,hu⟩
  apply Nat.le_antisymm
  · apply hd.length_le_of_subset (l₂:=p::ys)
    intro q hq
    by_cases hh : q=p
    · exact List.mem_cons.mpr (Or.inl hh)
    exact List.mem_cons_of_mem _ ((he q hh).mp hq)
  apply ht.length_le_of_subset
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hy
  · exact hp
  exact (he q (fun h => hn (h ▸ hy))).mpr hy

theorem changed (s : State) (a : Nat) :
    (run s a).pos∈support s (a+1) ↔ (run s a).pos∉support s a := by
  rw [support_mem,support_mem,run_succ]
  simp only [step,LangtonsAnt.flip,ite_true]
  cases hh : s.board (run s a).pos <;> cases ht : (run s a).board (run s a).pos <;> decide

theorem fixed (hh : p≠(run s a).pos) :
    p∈support s (a+1) ↔ p∈support s a := by
  simp [support_mem,run_succ,step,LangtonsAnt.flip,hh]

theorem edge (hc : hue (run s a).pos=C) :
    if (run s a).pos∈support s a then mass s C a=mass s C (a+1)+1
    else mass s C (a+1)=mass s C a+1 := by
  have hu (n : Nat) : (part C (support s n)).Nodup := (XorArea.nodup s n).filter _
  have ht (n : Nat) : (run s a).pos∈part C (support s n) ↔ (run s a).pos∈support s n := by
    simp [part,hc]
  have he (q : Point) (hq : q≠(run s a).pos) :
      q∈part C (support s (a+1)) ↔ q∈part C (support s a) := by
    simp only [part,List.mem_filter,fixed hq]
  split
  · rename_i hh
    exact remove (hu a) (hu (a+1)) ((ht _).mpr hh)
      (fun h => (changed _ _).mp ((ht _).mp h) hh) (fun q h => (he q h).symm)
  rename_i hh
  exact remove (hu (a+1)) (hu a) ((ht _).mpr ((changed _ _).mpr hh))
    (fun h => hh ((ht _).mp h)) he

end
end LangtonsAnt.BlackCountBound.Sluice.RankFive
