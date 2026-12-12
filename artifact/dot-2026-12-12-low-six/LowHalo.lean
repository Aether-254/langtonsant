import HammingCorner
import LowPartners

/-!
# Late cluster discrepancies meet every quadrant

At a repeated pose the snapshots cannot agree with the core on a fixed
closed quadrant twice. Stabilization makes the required discrepancies
arbitrarily remote. For each axis the two closed half-planes through the
pose each contain at least two extra marks, by stripe pairing.
-/
namespace LangtonsAnt.LowBlack.Cluster
open BoardTrace Hamming
variable {s : State} {k n R B : Nat} {c : Cluster s k}

def Extra (c : Cluster s k) (n : Nat) (p : Point) : Prop :=
  (run s n).board p = true ∧ p ∉ c.marks

def Halo (c : Cluster s k) (n B : Nat) : Prop :=
  ∀ r, ∃ p, c.Extra n p ∧ p ∉ square B ∧ Quadrant r c.pos p

theorem extra_size (hn : c.sel n) {xs : List Point} (hd : xs.Nodup)
    (he : ∀ p ∈ xs, c.Extra n p) : c.marks.length + xs.length ≤ k := by
  have hu := List.nodup_append.mpr (show c.marks.Nodup ∧ xs.Nodup ∧
      ∀ a ∈ c.marks, ∀ p ∈ xs, a ≠ p from
    ⟨c.unique,hd,fun a ha p hp heq => (he p hp).2 (heq ▸ ha)⟩)
  have hs := c.size hn hu (by
    intro p hp
    rcases List.mem_append.mp hp with hm | hm
    · exact c.marked n hn p hm
    · exact (he p hm).1)
  rwa [List.length_append] at hs

theorem no_clear (c : Cluster s k) (r : Direction) :
    ∃ T, ∀ n ≥ T, c.sel n → ¬ Clear c.core.board r (run s n) := by
  by_cases h : ∃ i, c.sel i ∧ Clear c.core.board r (run s i)
  · obtain ⟨i,hi,hc⟩ := h
    refine ⟨i+1,fun n hn hs hg => ?_⟩
    have hx := clear_unique s hc hg ((c.pose i hi).1.trans (c.pose n hs).1.symm)
      ((c.pose i hi).2.trans (c.pose n hs).2.symm)
    omega
  · exact ⟨0,fun n _ hs hg => h ⟨n,hs,hg⟩⟩

theorem late_halo (c : Cluster s k) (B : Nat) :
    ∃ T, ∀ n ≥ T, c.sel n → c.Halo n B := by
  obtain ⟨A,hA⟩ := c.no_clear .north
  obtain ⟨C,hC⟩ := c.no_clear .east
  obtain ⟨D,hD⟩ := c.no_clear .south
  obtain ⟨E,hE⟩ := c.no_clear .west
  obtain ⟨T,hT⟩ := c.stabilizes (square B)
  refine ⟨A+C+D+E+T,fun n hn hs r => ?_⟩
  have hr : ¬ Clear c.core.board r (run s n) := by
    cases r
    · exact hA n (by omega) hs
    · exact hC n (by omega) hs
    · exact hD n (by omega) hs
    · exact hE n (by omega) hs
  unfold Clear at hr
  rw [(c.pose n hs).1] at hr
  simp only [Classical.not_forall] at hr
  obtain ⟨p,hp,he⟩ := hr
  exact ⟨p,c.extra hs he,fun hm => he (hT n (by omega) hs p hm),hp⟩

def Side (positive : Bool) (a x : Int) : Prop := if positive then a ≤ x else x ≤ a

private theorem quadrant_sides (b positive upper : Bool) :
    ∃ r, ∀ u z, Quadrant r u z →
      Side positive (coord b u) (coord b z) ∧ Side upper (coord (!b) u) (coord (!b) z) := by
  cases b <;> cases positive <;> cases upper
  · exact ⟨.south,by simp [Quadrant,rotatePoint,Side,coord]⟩
  · exact ⟨.east,by simp [Quadrant,rotatePoint,Side,coord,and_comm]⟩
  · exact ⟨.west,by simp [Quadrant,rotatePoint,Side,coord,and_comm]⟩
  · exact ⟨.north,by simp [Quadrant,rotatePoint,Side,coord]⟩
  · exact ⟨.south,by simp [Quadrant,rotatePoint,Side,coord,and_comm]⟩
  · exact ⟨.west,by simp [Quadrant,rotatePoint,Side,coord]⟩
  · exact ⟨.east,by simp [Quadrant,rotatePoint,Side,coord]⟩
  · exact ⟨.north,by simp [Quadrant,rotatePoint,Side,coord,and_comm]⟩

theorem Fence.partner_extra (h : c.Fence R) (hn : c.sel n) (b : Bool) {p : Point}
    (hp : R < (coord b p).natAbs) (hb : (run s n).board p = true) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ c.Extra n q := by
  obtain ⟨q,hq,he,hd⟩ := h.partner n hn b p hp hb
  exact ⟨q,hq,he,hd,h.off b (by rw [he];exact hp)⟩

theorem Halo.pair (h : c.Halo n B) (hf : c.Fence R) (hr : R ≤ B)
    (hc : ∀ b, (coord b c.pos).natAbs ≤ B) (hn : c.sel n) (b positive : Bool) :
    ∃ p q, p ≠ q ∧ c.Extra n p ∧ c.Extra n q ∧
      Side positive (coord b c.pos) (coord b p) ∧ Side positive (coord b c.pos) (coord b q) := by
  obtain ⟨r,hr'⟩ := quadrant_sides b positive true
  obtain ⟨t,ht⟩ := quadrant_sides b positive false
  obtain ⟨p,hp,hg,ha⟩ := h r
  obtain ⟨q,hq,_,hd⟩ := h t
  obtain ⟨hx,hy⟩ := hr' _ _ ha
  obtain ⟨hx',hy'⟩ := ht _ _ hd
  by_cases he : p = q
  · subst q
    change coord (!b) c.pos ≤ coord (!b) p at hy
    change coord (!b) p ≤ coord (!b) c.pos at hy'
    have hu := hc (!b)
    have hv : R < (coord b p).natAbs := by
      apply Nat.lt_of_not_ge
      intro hw
      apply hg
      apply mem_square <;> cases b <;> simp [coord] at hu hy hy' hw <;> omega
    obtain ⟨z,hz,he,hm⟩ := hf.partner_extra hn b hv hp.1
    exact ⟨p,z,Ne.symm hz,hp,hm,hx,by rw [he];exact hx⟩
  · exact ⟨p,q,he,hp,hq,hx,hx'⟩

end LangtonsAnt.LowBlack.Cluster
