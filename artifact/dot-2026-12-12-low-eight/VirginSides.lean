import VirginFront

/-!
# Four far quadrant witnesses force two opposite fresh frontiers

The orientation d is used only to rotate a side into the eastern
direction. Opposite sides are disjoint by the signs of the very same
coordinate. No appeal to distinctness of the quadrant witnesses is
needed: such witnesses can themselves lie on quadrant boundaries.
-/
namespace LangtonsAnt.VirginCorner
open LowBlack Hamming

def Small (R : Nat) (p : Point) : Prop :=
  p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R

def Reach (u : State) (R : Nat) (d : Direction) : Prop :=
  ∃ p : Point, (R : Int)+2 ≤ (rotatePoint d p).1 ∧ u.board p = true

def Four (u : State) (R : Nat) (d : Direction) : Prop :=
  ∃ xs : List Point, xs.Nodup ∧ 4 ≤ xs.length ∧
    ∀ p ∈ xs, (R : Int) < (rotatePoint d p).1 ∧ u.board p = true

def Opposed (u : State) (R : Nat) : Prop :=
  (Four u R .north ∧ Four u R .south) ∨ (Four u R .east ∧ Four u R .west)

def Witnesses (u : State) (R : Nat) : Prop :=
  ∀ r, ∃ p, Quadrant r u.pos p ∧ p ∉ square (R+1) ∧ u.board p = true

theorem Small.rotated {R : Nat} {p : Point} (h : Small R p) (d : Direction) :
    (rotatePoint d p).1 ≤ (R : Int) := by
  unfold Small at h
  cases d <;> simp only [rotatePoint] <;> omega

theorem four_rotated {s : State} {n R : Nat} (hs : Small R s.pos) (ht : Small R (run s n).pos)
    (hf : ∀ p, s.board p = true → Small R p) {d : Direction}
    (h : Reach (run s n) R d) : Four (run s n) R d := by
  obtain ⟨p,hp,hb⟩ := h
  let v := rotateState d s
  have ha : v.pos.1 < (R : Int)+2-1 := by
    change (rotatePoint d s.pos).1 < _
    have := hs.rotated d;omega
  have hz : (run v n).pos.1 < (R : Int)+2-1 := by
    unfold v;rw [rotate_run]
    change (rotatePoint d (run s n).pos).1 < _
    have := ht.rotated d;omega
  have fresh (q : Point) (hq : (R : Int)+2-1 ≤ q.1) : v.board q = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hh := (hf (rotatePoint (inverseRotation d) q) hb).rotated d
    rw [inverse_rotatePoint] at hh;omega
  have he : (run v n).board (rotatePoint d p) = true := by
    unfold v;rw [rotate_run]
    simpa only [rotateState,rotatePoint_inverse] using hb
  obtain ⟨xs,hd,hl,hx⟩ := black_far ha hz fresh ⟨_,hp,he⟩
  let f := rotatePoint (inverseRotation d)
  refine ⟨xs.map f,?_,by rw [List.length_map];exact hl,?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    apply (List.nodup_iff_pairwise_ne.mp hd).map f
    intro a b hn heq
    exact hn (by simpa only [f,inverse_rotatePoint] using congrArg (rotatePoint d) heq)
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hg,hh⟩ := hx a ha
    unfold v at hh
    rw [rotate_run] at hh
    exact ⟨by unfold f;rw [inverse_rotatePoint];omega,hh⟩

theorem opposed_reach {u : State} {R : Nat} (h : Witnesses u R) (hu : Small R u.pos) :
    (Reach u R .north ∧ Reach u R .south) ∨ (Reach u R .east ∧ Reach u R .west) := by
  unfold Small at hu
  have large (p : Point) (hp : p ∉ square (R+1)) :
      R+1 < p.1.natAbs ∨ R+1 < p.2.natAbs := by
    by_cases hx : R+1 < p.1.natAbs
    · exact Or.inl hx
    · exact Or.inr (Nat.lt_of_not_ge fun hy => hp (mem_square (by omega) hy))
  have ne : Reach u R .north ∨ Reach u R .east := by
    obtain ⟨p,hh,hp,hb⟩ := h .north
    simp only [Quadrant,rotatePoint] at hh
    rcases large _ hp with hx | hy
    · exact Or.inl ⟨p,by simp only [rotatePoint];omega,hb⟩
    · exact Or.inr ⟨p,by simp only [rotatePoint];omega,hb⟩
  have nw : Reach u R .south ∨ Reach u R .east := by
    obtain ⟨p,hh,hp,hb⟩ := h .east
    simp only [Quadrant,rotatePoint] at hh
    rcases large _ hp with hx | hy
    · exact Or.inl ⟨p,by simp only [rotatePoint];omega,hb⟩
    · exact Or.inr ⟨p,by simp only [rotatePoint];omega,hb⟩
  have sw : Reach u R .south ∨ Reach u R .west := by
    obtain ⟨p,hh,hp,hb⟩ := h .south
    simp only [Quadrant,rotatePoint] at hh
    rcases large _ hp with hx | hy
    · exact Or.inl ⟨p,by simp only [rotatePoint];omega,hb⟩
    · exact Or.inr ⟨p,by simp only [rotatePoint];omega,hb⟩
  have se : Reach u R .north ∨ Reach u R .west := by
    obtain ⟨p,hh,hp,hb⟩ := h .west
    simp only [Quadrant,rotatePoint] at hh
    rcases large _ hp with hx | hy
    · exact Or.inl ⟨p,by simp only [rotatePoint];omega,hb⟩
    · exact Or.inr ⟨p,by simp only [rotatePoint];omega,hb⟩
  by_cases hx : Reach u R .north
  · by_cases hy : Reach u R .south
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨nw.resolve_left hy,sw.resolve_left hy⟩
  · exact Or.inr ⟨ne.resolve_left hx,se.resolve_left hx⟩

theorem opposed {s : State} {n R : Nat} (hs : Small R s.pos) (ht : Small R (run s n).pos)
    (hf : ∀ p, s.board p = true → Small R p) (hw : Witnesses (run s n) R) :
    Opposed (run s n) R :=
  (opposed_reach hw ht).imp
    (fun h => ⟨four_rotated hs ht hf h.1,four_rotated hs ht hf h.2⟩)
    (fun h => ⟨four_rotated hs ht hf h.1,four_rotated hs ht hf h.2⟩)

theorem Opposed.eight {u : State} {R : Nat} (h : Opposed u R) :
    ∃ xs : List Point, xs.Nodup ∧ 8 ≤ xs.length ∧ ∀ q ∈ xs, ¬ Small R q ∧ u.board q = true := by
  obtain ⟨d,e,ho,hd,he⟩ : ∃ d e, (∀ p, (rotatePoint d p).1 = -(rotatePoint e p).1) ∧
      Four u R d ∧ Four u R e := by
    rcases h with h | h
    · exact ⟨.north,.south,by simp [rotatePoint],h⟩
    · exact ⟨.east,.west,by simp [rotatePoint],h⟩
  obtain ⟨xs,hx,lx,mx⟩ := hd
  obtain ⟨ys,hy,ly,my⟩ := he
  have hd : (xs ++ ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hx,hy,fun p hp q hq he => ?_⟩
    subst q
    have ha := (mx _ hp).1
    have hb := (my _ hq).1
    rw [ho] at ha
    omega
  refine ⟨xs++ys,hd,by rw [List.length_append];omega,fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hp | hp
  · exact ⟨fun hs => Int.not_lt.mpr (hs.rotated d) (mx _ hp).1,(mx _ hp).2⟩
  · exact ⟨fun hs => Int.not_lt.mpr (hs.rotated e) (my _ hp).1,(my _ hp).2⟩

end LangtonsAnt.VirginCorner
