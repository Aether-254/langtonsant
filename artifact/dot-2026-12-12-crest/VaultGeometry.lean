import VaultCover

/-!
# Period-free wall charges for cyclic drift (3,−3)

All public inequalities are stated directly on the original cyclic
word. In particular the upper-wall assertion has no hidden clock cap,
no selected phase, and no hypothesis about the other wall.
-/
namespace LangtonsAnt.RankPorts.Vault

def charge (P : Nat) (r : Nat → Bool) (s : Bool) (n : Nat) :=
  (List.range P).countP fun i =>
    decide (heightAt P r s i < n ∧ heightAt P r s i < heightAt P r s (i+1))

theorem Word.mass_charge (w : Word) (s : Bool) (n : Nat) :
    w.mass s n = charge w.P w.read s n := by
  symm
  unfold charge Word.mass Word.cost
  apply split_count
  intro i _
  change (if decide (w.height s i < n ∧ w.height s i < w.height s (i+1))
          then 1 else 0) = _
  rw [Word.height_step]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Word.heads_iff]
  cases parity (layer (wordPos w.read i)) <;>
    by_cases ht : w.height s i < n <;> by_cases hx : beta w.read i = s <;>
    simp [ht,hx] <;> omega

theorem Word.mass_full (w : Word) (s : Bool) : 2*w.mass s w.span = w.P := by
  have ht := wordPos_bounds w.read w.P
  rw [show wordPos w.read w.P = (3,-3) from w.drift] at ht
  have hp := w.period
  unfold mass
  rw [w.cost_total,w.cost_total]
  cases s <;> simp [money] at ht ⊢ <;> omega

theorem Word.split_mass (w : Word) (s : Bool) {d n : Nat} (h : d+n=w.span) :
    2*(w.mass s d + w.mass (!s) n) = w.P := by
  have he := w.cost_split s h false
  have ho := w.cost_split s h true
  have ht := w.mass_full s
  unfold mass at ht ⊢
  rw [w.cost_total,w.cost_total] at ht
  simp only [Bool.not_false,Bool.not_true] at he ho
  omega

variable {P : Nat} {r : Nat → Bool}

theorem choose (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (s : Bool) (n : Nat) (hw : (n : Int) ≤ layerWidth P r) :
    ∃ w : Word, w.P = P ∧ w.read = r ∧ w.side = s ∧ w.depth = n := by
  obtain ⟨j,hj,hj'⟩ : ∃ j, j < P ∧ (n : Int) ≤ heightAt P r s j := by
    unfold layerWidth at hw
    cases s
    · obtain ⟨j,hj,he⟩ := exists_topLayer_phase (w:=r) h.pos_period
      exact ⟨j,hj,by simp [heightAt,he];omega⟩
    · obtain ⟨j,hj,he⟩ := exists_botLayer_phase (w:=r) h.pos_period
      exact ⟨j,hj,by simp [heightAt,he];omega⟩
  exact ⟨⟨P,r,h,hd,s,n,j,hj,hj',.red⟩,rfl,rfl,rfl,rfl⟩

theorem top_charge (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    {n : Nat} (hn : 0 < n) (hn' : n ≤ 7) (hw : (n : Int) ≤ layerWidth P r) :
    Triad.lower n ≤ charge P r true n := by
  obtain ⟨w,rfl,rfl,hs,he⟩ := choose h hd true n hw
  rw [← w.mass_charge]
  exact (cover w hs.symm he.symm hn hn').1

theorem budget (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    {d n : Nat} (hw : (d : Int)+n ≤ layerWidth P r) :
    2*(charge P r true d + charge P r false n + ((layerWidth P r).toNat-(d+n))) ≤ P := by
  obtain ⟨w,rfl,rfl,_,_⟩ := choose h hd true d (by omega)
  have hy : d+n ≤ w.span := by unfold Word.span;omega
  have hg := w.mass_gap false (show n ≤ w.span-d by omega) (by omega)
  have hm := w.split_mass true (show d+(w.span-d)=w.span by omega)
  simp only [Bool.not_true] at hm
  rw [← w.mass_charge,← w.mass_charge]
  change 2*(w.mass true d + w.mass false n + (w.span-(d+n))) ≤ w.P
  omega

theorem top_seven (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 7 ≤ layerWidth P r) : 36 ≤ charge P r true 7 :=
  top_charge h hd (n:=7) (by decide) (by decide) hw

theorem overhead_top (h : ConsistentWord P r) (hd : wordDrift P r = (3,-3))
    (hw : 7 ≤ layerWidth P r) : 2*layerWidth P r + 58 ≤ (P : Int) := by
  have := budget h hd (d:=7) (n:=0) (by omega)
  have := top_seven h hd hw
  omega

end LangtonsAnt.RankPorts.Vault
