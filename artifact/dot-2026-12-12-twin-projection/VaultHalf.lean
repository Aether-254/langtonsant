import VaultWall

/-!
# Half-row counting on a projected wall

Count phases on rows of the same parity as the innermost retained
row, not all retained phases. A discrete potential identifies this
count with the number of inward crossings, also for disconnected
windows in cyclic time. No lower bound on the height is required.
-/
namespace LangtonsAnt.RankPorts.Vault

private theorem support (xs : List Int) (z : Int) :
    ∃ ys : List Int, ys ⊆ xs ∧ ys.Nodup ∧ ys.length=squeeze xs z := by
  induction xs with
  | nil => exact ⟨[],List.Subset.refl _,List.nodup_nil,rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,hs,hn,he⟩ := ih
    rw [squeeze]
    split
    next => exact ⟨ys,fun _ hm => List.mem_cons_of_mem _ (hs hm),hn,he⟩
    next h =>
      refine ⟨x::ys,?_,List.nodup_cons.mpr ⟨?_,hn⟩,by rw [List.length_cons,he]⟩
      · intro a ha
        rcases List.mem_cons.mp ha with hx|hy
        · exact List.mem_cons.mpr (.inl hx)
        · exact List.mem_cons_of_mem _ (hs hy)
      · exact fun hm => h (.inl (hs hm))

theorem squeeze_cover {xs ys : List Int} (h : xs ⊆ ys) (z : Int) :
    squeeze xs z ≤ ys.length := by
  obtain ⟨l,hs,hn,he⟩ := support xs z
  rw [← he]
  exact hn.length_le_of_subset (hs.trans h)

namespace Wall
variable (w : Wall)

def marked (i : Nat) := decide
  (w.height i < w.depth ∧ ((w.depth:Int)-w.height i)%2 = 1)

def cover := (List.range w.period).filter w.marked

theorem mem_cover {i : Nat} :
    i ∈ w.cover ↔ i ∈ w.window.live ∧ ((w.depth:Int)-w.height i)%2=1 := by
  rw [cover,List.mem_filter,List.mem_range,marked,decide_eq_true_eq,mem,and_assoc]

private def bank (i : Nat) : Int := max 0 (((w.depth:Int)-w.height i)/2)

private theorem balance {i : Nat} (hi : i<w.period) :
    (if w.marked i then (1:Int) else 0) + w.bank i =
      (if w.up w.depth i then 1 else 0) + w.bank (i+1) := by
  have := w.step i hi
  simp only [marked,up,decide_eq_true_eq,bank]
  split <;> split <;> omega

theorem length_cover : w.cover.length = w.charge w.depth := by
  have hh (n : Nat) (hn : n≤w.period) :
      (((List.range n).countP w.marked):Int) + w.bank 0 =
      (List.range n).countP (w.up w.depth) + w.bank n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := w.balance (i:=n) hn
      have := ih (by omega)
      rw [List.range_succ]
      simp only [List.countP_append,List.countP_singleton] at *
      cases hm : w.marked n <;> cases hu : w.up w.depth n <;>
        simp [hm,hu] at h ⊢ <;> omega
  have he := hh w.period (Nat.le_refl _)
  unfold bank at he
  rw [w.cycle] at he
  rw [cover,← List.countP_eq_length_filter,charge]
  omega

end Wall
end LangtonsAnt.RankPorts.Vault
