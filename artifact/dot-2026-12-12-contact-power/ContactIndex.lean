import ContactBlock

/-!
# One integer per discovered error

Restart the comparison at the original pose after each correction to
the reference. A code word supplies only the times of the successive
discoveries; their coordinates are recovered by the comparison runs.
The final three discrepancies are charged to a radius-three ball.
-/
namespace LangtonsAnt.Hamming.Contact

def degree : Nat → Nat
  | 0 | 1 | 2 | 3 => 1
  | j+4 => degree (j+3) + degree j

theorem degree_step (j : Nat) : degree (j+4) = degree (j+3) + degree j := by
  rw [degree]

theorem degree_pos (k : Nat) : 0 < degree k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 => exact Nat.zero_lt_one
    | j+4 => rw [degree];exact Nat.add_pos_left (ih _ (by omega)) _

theorem degree_next (k : Nat) : degree k ≤ degree (k+1) := by
  match k with
  | 0 | 1 | 2 => exact Nat.le_refl _
  | j+3 => rw [degree_step];omega

theorem degree_mono {j k : Nat} (h : j ≤ k) : degree j ≤ degree k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (degree_next _)

theorem degree_cap {j k : Nat} (hj : j < k) (hk : 4 ≤ k) : degree j ≤ degree k - 1 := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+4 := ⟨k-4,by omega⟩
  have := degree_mono (show j ≤ i+3 by omega)
  have := degree_pos i
  rw [degree_step]
  omega

def cost : Nat → Nat → Nat
  | 0,_ => 0
  | r+1,j => degree j + cost r (j+1)

theorem cost_sum (r j : Nat) : degree (j+3) + cost r j = degree (j+r+3) := by
  induction r generalizing j with
  | zero => simp [cost]
  | succ r ih =>
    rw [cost,← Nat.add_assoc,← degree_step,show j+4=j+1+3 by omega,ih]
    congr 1
    omega

theorem cost_all {k : Nat} (hk : 3 ≤ k) : cost (k-3) 0 = degree k - 1 := by
  have h := cost_sum (k-3) 0
  rw [show 0+(k-3)+3=k by omega,show degree (0+3)=1 by rfl] at h
  omega

def Coded (p : Point) (d : Direction) (B : Nat) : Nat → Nat → Board → State → Prop
  | 0,_,b,u => Ball b 3 u
  | r+1,j,b,u =>
    ∃ i ∈ List.range (B^degree j),
      Coded p d B r (j+1) (flip b (run ⟨b,p,d⟩ i).pos) u

def Slow (c : Board) (k B : Nat) (u : State) : Prop :=
  ∃ j ∈ List.range k, Delayed c k j (B^degree j) u

def Regular (c : Board) (k B : Nat) (u : State) : Prop :=
  Ball c k u ∧ Coded u.pos u.dir B (k-3) 0 c u

theorem peel {c : Board} {k : Nat} {u : State} (h : Ball c k u) (B r j : Nat)
    (hj : j+r+3=k) (b : Board) (xs : List Point)
    (hd : xs.Nodup) (hl : xs.length=r+3)
    (he : ∀ p, p ∈ xs ↔ u.board p ≠ b p)
    (hf : ∀ p ∈ xs, u.board p ≠ c p) :
    Coded u.pos u.dir B r j b u ∨ Slow c k B u := by
  induction r generalizing j b xs with
  | zero =>
    left
    rw [Coded]
    exact ⟨xs,by omega,fun p hp => (he p).mpr hp⟩
  | succ r ih =>
    let v := compareAt b u
    let L := B^degree j
    by_cases ht : ∃ i ∈ List.range L, (run v i).pos ∈ xs
    · obtain ⟨i,hi,hp⟩ := ht
      let q := (run v i).pos
      have hn : (xs.erase q).length = r+3 := by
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
      rw [Delayed,ite_eq_right (show ¬ j+1=k by omega)]
      refine ⟨h,xs,hd,by omega,fun p hp i hi => ?_⟩
      rw [avoids he hv p hp i hi]
      exact hf p hp

theorem classify {c : Board} {k : Nat} {u : State} (hk : 4 ≤ k)
    (h : Ball c k u) (B : Nat) : Regular c k B u ∨ Slow c k B u := by
  obtain ⟨xs,hd,hl,he⟩ := discrepancy_set h
  by_cases hu : xs.length=k
  · exact (peel h B (k-3) 0 (by omega) c xs hd (by omega) he
      (fun p hp => (he p).mp hp)).imp_left (fun hcode => ⟨h,hcode⟩)
  · right
    refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
    rw [Delayed,ite_eq_left (show k-1+1=k by omega)]
    exact ⟨xs,by omega,fun p hp => (he p).mpr hp⟩

theorem code_count (p : Point) (d : Direction) (B r j : Nat) (b : Board)
    (s : State) (n : Nat) :
    count (Coded p d B r j b) s n ≤ B^cost r j * 149184 := by
  induction r generalizing b j with
  | zero =>
    rw [cost,Nat.pow_zero,Nat.one_mul]
    exact three_bound b s n
  | succ r ih =>
    have hh : Coded p d B (r+1) j b = (fun u =>
        ∃ i ∈ List.range (B^degree j), Coded p d B r (j+1)
          (flip b (run ⟨b,p,d⟩ i).pos) u) := by funext u;rw [Coded]
    rw [hh,cost,Nat.pow_add,Nat.mul_assoc]
    have ha := count_union (List.range (B^degree j))
      (fun i => Coded p d B r (j+1) (flip b (run ⟨b,p,d⟩ i).pos)) (s := s) (n := n)
      (fun i _ => ih (j+1) (flip b (run ⟨b,p,d⟩ i).pos))
    rwa [List.length_range] at ha

def units (k : Nat) := (2*k+3)^2 * (4*149184)

theorem regular_count (c : Board) {k : Nat} (hk : 4 ≤ k) (B : Nat) (s : State) (n : Nat) :
    count (Regular c k B) s n ≤ units k * B^(degree k-1) := by
  by_cases he : ∃ i < n, Ball c k (run s i)
  · obtain ⟨i,_,xs,hl,hc⟩ := he
    let a : Anchor s c k := ⟨i,xs,hl,hc⟩
    let P := fun u => ∃ p ∈ a.poses, ∃ d ∈ dirs, Coded p d B (k-3) 0 c u
    have hm : count (Regular c k B) s n ≤ count P s n :=
      Scales.count_mono (fun _ _ h => ⟨_,a.on_grid h.1,_,mem_dirs _,h.2⟩)
    apply Nat.le_trans hm
    unfold P units
    rw [← a.poses_length,Nat.mul_assoc,Nat.mul_assoc]
    apply count_union a.poses
    intro p _
    change _ ≤ dirs.length * _
    apply count_union dirs
    intro d _
    have hh := code_count p d B (k-3) 0 c s n
    rwa [cost_all (show 3 ≤ k by omega),Nat.mul_comm] at hh
  · rw [count_none (fun i hi h => he ⟨i,hi,h.1⟩)]
    exact Nat.zero_le _

end LangtonsAnt.Hamming.Contact
