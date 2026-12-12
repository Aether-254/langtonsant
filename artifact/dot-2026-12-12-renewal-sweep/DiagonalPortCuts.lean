import DiagonalPortBudget

/-!
A cut in a fresh, sufficiently remote part of a captured trajectory has
a much smaller crossing alphabet: *individual* entry levels have quotas.
We charge the arrival to the forward upper cone, and its predecessor to
the half-turned lower cone. No cyclic word assumption is used.
-/
namespace LangtonsAnt.DiagonalStrip.Ports

def timesAt (s : State) (X H : Int) (n : Nat) : List Nat :=
  (List.range n).filter fun i => decide (EastEntry s (X-1) i ∧ weight (run s (i+1)).pos = H)

@[simp] theorem mem_timesAt {s : State} {X H : Int} {n i : Nat} :
    i ∈ timesAt s X H n ↔ i < n ∧ EastEntry s (X-1) i ∧ weight (run s (i+1)).pos = H := by
  simp [timesAt,-run_succ]

private theorem event {s : State} {X H : Int} {i : Nat}
    (he : EastEntry s (X-1) i) (hH : weight (run s (i+1)).pos = H) :
    (run s (i+1)).pos = (X,H-X) ∧ (run s i).pos = (X-1,H-X) ∧
    (run s (i+1)).dir = .east := by
  obtain ⟨hx,hx',hd⟩ := eastEntry_positions he
  have hmove : (run s (i+1)).pos = move (run s i).pos (run s (i+1)).dir := rfl
  rw [hd] at hmove
  have h₁ : (run s (i+1)).pos = (X,H-X) := by
    unfold weight at hH
    apply Prod.ext <;> simp only <;> omega
  rw [h₁] at hmove
  simp only [move,Prod.mk.injEq] at hmove
  exact ⟨h₁,by apply Prod.ext <;> simp only <;> omega,hd⟩

private theorem arrival_and_launch (s : State) (X H : Int) (n : Nat) :
    (timesAt s X H n).length ≤ count s (X,H-X) true true (n+1) ∧
    (timesAt s X H n).length ≤ count (rotateState .south s)
      (rotatePoint .south (X-1,H-X)) false false n := by
  induction n with
  | zero => simp [timesAt]
  | succ n ih =>
    have hstep : (timesAt s X H (n+1)).length = (timesAt s X H n).length +
        if EastEntry s (X-1) n ∧ weight (run s (n+1)).pos = H then 1 else 0 := by
      by_cases he : EastEntry s (X-1) n ∧ weight (run s (n+1)).pos = H <;>
        simp [timesAt,List.range_succ,he,-run_succ]
    rw [hstep]
    constructor
    · apply Nat.add_le_add ih.1
      split
      next h =>
        obtain ⟨hp,_,hd⟩ := event h.1 h.2
        simp [hit,hp,hd,up,-run_succ]
      next => omega
    · apply Nat.add_le_add ih.2
      split
      next h =>
        obtain ⟨_,hp,hd⟩ := event h.1 h.2
        have hi : (run (rotateState .south s) n).pos = rotatePoint .south (X-1,H-X) := by
          rw [rotate_run]
          exact congrArg (rotatePoint .south) hp
        have hj : (step (run (rotateState .south s) n)).dir = .west := by
          change (run (rotateState .south s) (n+1)).dir = .west
          rw [rotate_run]
          change rotateDir .south (run s (n+1)).dir = .west
          rw [hd]
          rfl
        simp [hit,hi,hj,up]
      next => omega

/-- The entire depth-W retrograde cone lies to the right of the initial
support and does not include the initial head. -/
def FreshCut (s : State) (X : Int) (W : Nat) : Prop :=
  ∀ q : Point, X-W ≤ q.1 → s.pos ≠ q ∧ s.board q = false

private theorem rotate_axis (s : State) :
    axisParity (rotateState .south s) = axisParity s := by
  cases hd : s.dir <;> simp [axisParity,hd,rotateState,rotateDir,Direction.right,
    Direction.horizontal,weight,rotatePoint] <;> omega

/-- From level h above B, use the smaller of a depth W-h upper arrival
budget and a depth h-1 lower departure budget. -/
def quota (W h : Nat) : Nat := min (budget (W-h) false) (budget (h-1) true)

theorem entry_quota {s : State} {X B : Int} {W h : Nat}
    (hlo : 1 ≤ h) (hhi : h ≤ W) (hp : (B+h+1)%2 = axisParity s)
    (hc : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (hf : FreshCut s X W) (n : Nat) :
    (timesAt s X (B+h) n).length ≤ quota W h := by
  let H := B + (h:Int)
  let p : Point := (X,H-X)
  let q := rotatePoint .south (X-1,H-X)
  have hpu : weight p = H := by dsimp [weight,p]; omega
  have hqu : weight q = 1-H := by dsimp [weight,q,rotatePoint]; omega
  have hu : Ceiling s p (W-h) := by
    intro i _ _
    have := hc i
    dsimp [H] at hpu
    omega
  have huf : FreshCone s p (W-h) := by
    intro r hx _ _
    exact hf r (by change X ≤ r.1 at hx; omega)
  have hl : Ceiling (rotateState .south s) q (h-1) := by
    intro i _ _
    rw [rotate_run]
    change weight (rotatePoint .south (run s i).pos) ≤ _
    have := hc i
    simp only [weight,rotatePoint] at this ⊢
    dsimp [q,H,rotatePoint]
    omega
  have hlf : FreshCone (rotateState .south s) q (h-1) := by
    intro r _ hy hv
    let u := rotatePoint .south r
    have hu : X-W ≤ u.1 := by
      change -(H-X) ≤ r.2 at hy
      rw [hqu] at hv
      change X-W ≤ -r.1
      dsimp [weight,H] at hv hy
      omega
    obtain ⟨hne,hwhite⟩ := hf u hu
    refine ⟨?_,hwhite⟩
    intro he
    have hh := congrArg (rotatePoint (inverseRotation .south)) he
    change rotatePoint (inverseRotation .south) (rotatePoint .south s.pos) = u at hh
    exact hne ((rotatePoint_inverse _ _).symm.trans hh)
  have hh : upperColor s p = false := by
    simp only [upperColor,hpu,decide_eq_false_iff_not]
    dsimp [H]
    omega
  have hv : upperColor (rotateState .south s) q = true := by
    simp only [upperColor,hqu,rotate_axis,decide_eq_true_eq]
    dsimp [H]
    omega
  have a := (fresh_bound hu huf (n+1)).1
  have b := (fresh_bound hl hlf n).2
  rw [hh] at a
  rw [hv] at b
  obtain ⟨ha,hb⟩ := arrival_and_launch s X H n
  exact Nat.le_min.mpr ⟨Nat.le_trans ha a,Nat.le_trans hb b⟩

def freshBudget (W : Nat) : Nat :=
  ((List.range (W/2)).map (fun j => quota W (2*(j+1)))).sum

private theorem flat_le (xs : List Nat) (f : Nat → List Nat) (g : Nat → Nat)
    (h : ∀ i ∈ xs, (f i).length ≤ g i) :
    (xs.flatMap f).length ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun i hi => h i (by simp [hi]))
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    omega

/-- East entries at a fresh cut can only land at horizontal-axis levels
2, 4, … relative to B under the indicated axis alignment. -/
theorem entry_level {s : State} {X B : Int} {W i : Nat}
    (ha : (B+1)%2 = axisParity s)
    (hc : ∀ j, B ≤ weight (run s j).pos ∧ weight (run s j).pos ≤ B+W)
    (he : EastEntry s (X-1) i) :
    ∃ j < W/2, weight (run s (i+1)).pos = B + (2*(j+1) : Nat) := by
  have hd := (eastEntry_positions he).2.2
  have hw : weight (run s (i+1)).pos = weight (run s i).pos+1 := by
    change weight (move (run s i).pos (run s (i+1)).dir) = _
    rw [hd]
    unfold move weight
    simp only
    omega
  have hp := ha.trans (axisParity_run s (i+1)).symm
  unfold axisParity at hp
  rw [hd] at hp
  change (B+1)%2 = (weight (run s (i+1)).pos + 1)%2 at hp
  have := hc i
  have := hc (i+1)
  refine ⟨(weight (run s (i+1)).pos-B).toNat/2-1,by omega,by omega⟩

theorem fresh_entry_bound {s : State} {X B : Int} {W : Nat}
    (ha : (B+1)%2 = axisParity s)
    (hc : ∀ i, B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (hf : FreshCut s X W) (n : Nat) :
    (eastEntryTimes s (X-1) n).length ≤ freshBudget W := by
  let f := fun j : Nat => timesAt s X (B + (2*(j+1) : Nat)) n
  have hsub : eastEntryTimes s (X-1) n ⊆ (List.range (W/2)).flatMap f := by
    intro i hi
    obtain ⟨hn,he⟩ := mem_eastEntryTimes.mp hi
    obtain ⟨j,hj,hw⟩ := entry_level ha hc he
    exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,mem_timesAt.mpr ⟨hn,he,hw⟩⟩
  have hnodup : (eastEntryTimes s (X-1) n).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hnodup.length_le_of_subset hsub)
  unfold freshBudget
  apply flat_le
  intro j hj
  have := List.mem_range.mp hj
  exact entry_quota (by omega) (by omega) (by omega) hc hf n

theorem quota_ten :
    [2,4,6,8,10].map (quota 10) = [3,30,91,10,1] ∧ freshBudget 10 = 135 := by decide

theorem quota_twelve :
    [2,4,6,8,10,12].map (quota 12) = [3,30,273,91,10,1] ∧ freshBudget 12 = 408 := by decide

#print axioms entry_quota
#print axioms fresh_entry_bound
#print axioms quota_twelve

end LangtonsAnt.DiagonalStrip.Ports
