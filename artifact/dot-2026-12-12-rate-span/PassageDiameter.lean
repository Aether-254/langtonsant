import PassageIntervals

/-!
# Diameter of the observed path

The quantity charged is growth in the width of each coordinate interval,
not the radius from a chosen center. Initial intervals can be non-square
and need not be symmetric around the origin.
-/
namespace LangtonsAnt.FinitePassage

/-- The initial head and all initial black sites fit in the rectangle.
A different choice of coordinate origin changes none of its dimensions. -/
structure SeedRectangle (s : State) (a b c d : Int) : Prop where
  head : (a≤s.pos.1 ∧ s.pos.1≤b) ∧ (c≤s.pos.2 ∧ s.pos.2≤d)
  ink : ∀ p : Point, s.board p=true → (a≤p.1 ∧ p.1≤b) ∧ (c≤p.2 ∧ p.2≤d)

theorem SeedBox.rectangle {s : State} {R : Nat} (h : SeedBox s R) :
    SeedRectangle s (-R) R (-R) R := by
  constructor
  · have := h.1;unfold boxRadius at this;omega
  · intro p hp
    have := h.2 _ hp;unfold boxRadius at this;omega

/-- For each coordinate the two observations may be taken in either
order; choose the larger endpoint first. -/
theorem rectangle_records {s : State} {a b c d : Int} {N i j : Nat}
    (h : SeedRectangle s a b c d) (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    recordCharge N*(((run s i).pos.1-b).toNat+(a-(run s j).pos.1).toNat)≤N ∧
    recordCharge N*(((run s i).pos.2-d).toNat+(c-(run s j).pos.2).toNat)≤N := by
  refine ⟨interval_records h.head.1 (fun p hp => (h.ink p hp).1) hn hi hj,?_⟩
  have hy := interval_records (s := rotateState .east s) (a := c) (b := d) h.head.2
    (by
      intro p hp
      have hq := (h.ink (rotatePoint (inverseRotation .east) p) hp).2
      exact hq)
    (fun hw => hn hw.pullback) hi hj
  rw [rotate_run,rotate_run] at hy
  exact hy

private theorem positive_gap {a b x y : Int} {d : Nat}
    (hd : (b-a).toNat ≤ d) (he : y≤x) :
    (x-y).natAbs - d ≤ (x-b).toNat+(a-y).toNat := by omega

private theorem two_sided_gap {a b x y : Int} {d c N : Nat}
    (hd : (b-a).toNat ≤ d) (hp : c*((x-b).toNat+(a-y).toNat)≤N)
    (hm : c*((y-b).toNat+(a-x).toNat)≤N) : c*((x-y).natAbs-d)≤N := by
  by_cases h : y≤x
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (positive_gap hd h)) hp
  rw [show (x-y).natAbs=(y-x).natAbs by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (positive_gap hd (show x≤y by omega))) hm

/-- A bound on pairwise L∞ separation. The initial diameter is charged
only once, as is the expansion term. -/
theorem rectangle_diameter {s : State} {a b c d : Int} {N i j : Nat}
    (h : SeedRectangle s a b c d) (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) :
    recordCharge N*(boxRadius (subPoint (run s i).pos (run s j).pos)-
      max (b-a).toNat (d-c).toNat)≤N := by
  obtain ⟨hx,hy⟩ := rectangle_records h hn hi hj
  obtain ⟨hx',hy'⟩ := rectangle_records h hn hj hi
  have hx'' := two_sided_gap (Nat.le_max_left _ (d-c).toNat) hx hx'
  have hy'' := two_sided_gap (Nat.le_max_right (b-a).toNat _) hy hy'
  unfold boxRadius subPoint
  rw [Nat.max_def]
  split
  · exact hy''
  · exact hx''

theorem diameter_alternative {s : State} {R : Nat} (h : SeedBox s R) (N : Nat) :
    Witnessed s N ∨ ∀ i≤N, ∀ j≤N,
      recordCharge N*(boxRadius (subPoint (run s i).pos (run s j).pos)-2*R)≤N := by
  by_cases hn : Witnessed s N
  · exact Or.inl hn
  right; intro i hi j hj
  have hh := rectangle_diameter h.rectangle hn hi hj
  rw [show max ((R:Int)- -R).toNat ((R:Int)- -R).toNat=2*R by omega] at hh
  exact hh

theorem finite_support_diameter {s : State} (hf : FiniteSupport s.board)
    (h : ¬PeriodicTail s) :
    ∃ R : Nat, SeedBox s R ∧ ∀ N : Nat, ∀ i≤N, ∀ j≤N,
      recordCharge N*(boxRadius (subPoint (run s i).pos (run s j).pos)-2*R)≤N := by
  obtain ⟨R,hb⟩ := seed_box hf
  exact ⟨R,hb,fun N => (diameter_alternative hb N).resolve_left (fun hw => h hw.periodic)⟩

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.SeedBox.rectangle
#print axioms LangtonsAnt.FinitePassage.rectangle_records
#print axioms LangtonsAnt.FinitePassage.rectangle_diameter
#print axioms LangtonsAnt.FinitePassage.diameter_alternative
#print axioms LangtonsAnt.FinitePassage.finite_support_diameter
