import LatchRank

/-!
# Recording all but the final certified-radius discrepancies

The comparison ant starts at the queried pose on the current corrected
reference. Each symbol is just one observation time; that determines
the next coordinate. A failed observation budget supplies the same
persistent discrepancy set as in Contact.delayed_block.
-/
namespace LangtonsAnt.Hamming.Latch
open Contact

def Coded (A : Base) (p : Point) (d : Direction) (B : Nat) : Nat → Nat → Board → State → Prop
  | 0,_,b,u => Ball b A.radius u
  | r+1,j,b,u =>
    ∃ i ∈ List.range (B^degree A.radius j),
      Coded A p d B r (j+1) (flip b (run ⟨b,p,d⟩ i).pos) u

def Slow (A : Base) (c : Board) (k B : Nat) (u : State) : Prop :=
  ∃ j ∈ List.range k, Delayed c k j (B^degree A.radius j) u

def Regular (A : Base) (c : Board) (k B : Nat) (u : State) : Prop :=
  Ball c k u ∧ Coded A u.pos u.dir B (k-A.radius) 0 c u

theorem peel (A : Base) {c : Board} {k : Nat} {u : State} (h : Ball c k u) (B r j : Nat)
    (hj : j+r+A.radius=k) (b : Board) (xs : List Point)
    (hd : xs.Nodup) (hl : xs.length=r+A.radius)
    (he : ∀ p, p ∈ xs ↔ u.board p ≠ b p)
    (hf : ∀ p ∈ xs, u.board p ≠ c p) :
    Coded A u.pos u.dir B r j b u ∨ Slow A c k B u := by
  induction r generalizing j b xs with
  | zero =>
    left
    rw [Coded]
    exact ⟨xs,by omega,fun p hp => (he p).mpr hp⟩
  | succ r ih =>
    let v := compareAt b u
    let L := B^degree A.radius j
    by_cases ht : ∃ i ∈ List.range L, (run v i).pos ∈ xs
    · obtain ⟨i,hi,hp⟩ := ht
      let q := (run v i).pos
      have hn : (xs.erase q).length = r+A.radius := by
        rw [List.length_erase_of_mem hp]
        omega
      have hw : ∀ p ∈ xs.erase q, u.board p ≠ c p :=
        fun p hm => hf p (hd.mem_erase_iff.mp hm).2
      rcases ih (j+1) (by omega) (flip b q) (xs.erase q) (hd.erase q) hn
          (delete_mark hd he hp) hw with hcode|hs
      · left;rw [Coded];exact ⟨i,hi,hcode⟩
      · exact Or.inr hs
    · have hv (i : Nat) (hi : i < L) : (run v i).pos ∉ xs :=
        fun hp => ht ⟨i,List.mem_range.mpr hi,hp⟩
      right
      refine ⟨j,List.mem_range.mpr (by omega),?_⟩
      have := A.pos
      rw [Delayed,ite_eq_right (show ¬ j+1=k by omega)]
      refine ⟨h,xs,hd,by omega,fun p hp i hi => ?_⟩
      rw [avoids he hv p hp i hi]
      exact hf p hp

theorem classify (A : Base) {c : Board} {k : Nat} {u : State} (hk : A.radius < k)
    (h : Ball c k u) (B : Nat) : Regular A c k B u ∨ Slow A c k B u := by
  obtain ⟨xs,hd,hl,he⟩ := discrepancy_set h
  by_cases hu : xs.length=k
  · exact (peel A h B (k-A.radius) 0 (by omega) c xs hd (by omega) he
      (fun p hp => (he p).mp hp)).imp_left (fun hcode => ⟨h,hcode⟩)
  · right
    refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
    rw [Delayed,ite_eq_left (show k-1+1=k by omega)]
    exact ⟨xs,by omega,fun p hp => (he p).mpr hp⟩

theorem code_count (A : Base) (p : Point) (d : Direction) (B r j : Nat) (b : Board)
    (s : State) (n : Nat) :
    count (Coded A p d B r j b) s n ≤ B^cost A.radius r j * A.cap := by
  induction r generalizing b j with
  | zero =>
    rw [cost,Nat.pow_zero,Nat.one_mul]
    exact A.bound b s n
  | succ r ih =>
    have hh : Coded A p d B (r+1) j b = (fun u =>
        ∃ i ∈ List.range (B^degree A.radius j), Coded A p d B r (j+1)
          (flip b (run ⟨b,p,d⟩ i).pos) u) := by funext u;rw [Coded]
    rw [hh,cost,Nat.pow_add,Nat.mul_assoc]
    have ha := count_union (List.range (B^degree A.radius j))
      (fun i => Coded A p d B r (j+1) (flip b (run ⟨b,p,d⟩ i).pos)) (s := s) (n := n)
      (fun i _ => ih (j+1) (flip b (run ⟨b,p,d⟩ i).pos))
    rwa [List.length_range] at ha

def units (A : Base) (k : Nat) := (2*k+3)^2 * (4*A.cap)

theorem regular_count (A : Base) (c : Board) {k : Nat} (hk : A.radius < k) (B : Nat) (s : State) (n : Nat) :
    count (Regular A c k B) s n ≤ units A k * B^(degree A.radius k-1) := by
  by_cases he : ∃ i < n, Ball c k (run s i)
  · obtain ⟨i,_,xs,hl,hc⟩ := he
    let a : Anchor s c k := ⟨i,xs,hl,hc⟩
    let P := fun u => ∃ p ∈ a.poses, ∃ d ∈ dirs, Coded A p d B (k-A.radius) 0 c u
    have hm : count (Regular A c k B) s n ≤ count P s n :=
      Scales.count_mono (fun _ _ h => ⟨_,a.on_grid h.1,_,mem_dirs _,h.2⟩)
    apply Nat.le_trans hm
    unfold P units
    rw [← a.poses_length,Nat.mul_assoc,Nat.mul_assoc]
    apply count_union a.poses
    intro p _
    change _ ≤ dirs.length * _
    apply count_union dirs
    intro d _
    have hh := code_count A p d B (k-A.radius) 0 c s n
    rwa [cost_all (show A.radius ≤ k by omega),Nat.mul_comm] at hh
  · rw [count_none (fun i hi h => he ⟨i,hi,h.1⟩)]
    exact Nat.zero_le _

end LangtonsAnt.Hamming.Latch
