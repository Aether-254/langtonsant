import ReturnNeighbors

/-!
# Rectangular components of a two-neighbor closed set

The geometry is independent of the ant. It uses paths, not finiteness of
the closed set. Its components may be unbounded rectangles, and include
all lattice points between any of their members in the product order
after either coordinate is reversed as necessary.
-/
namespace LangtonsAnt.Returns

def Between (a b x : Int) : Prop := min a b ≤ x ∧ x ≤ max a b

def Inside (p q r : Point) : Prop := Between p.1 q.1 r.1 ∧ Between p.2 q.2 r.2

/-- Nearest-neighbor component of p in S. Empty if p ∉ S. -/
inductive Component (S : Point → Prop) (p : Point) : Point → Prop where
  | root (h : S p) : Component S p p
  | next {q u : Point} (path : Component S p q) (h : S u) (step : gap q u = 1) :
      Component S p u

variable {S : Point → Prop} {p q u : Point}

theorem Component.mem (h : Component S p q) : S q := by
  cases h with
  | root hp => exact hp
  | next _ hq _ => exact hq

theorem Component.base (h : Component S p q) : S p := by
  induction h with
  | root hp => exact hp
  | next _ _ _ ih => exact ih

theorem Component.trans (h : Component S p q) (h' : Component S q u) : Component S p u := by
  induction h' with
  | root => exact h
  | next _ hq hs ih => exact .next ih hq hs

theorem Component.symm (h : Component S p q) : Component S q p := by
  induction h with
  | root hp => exact .root hp
  | next path hq hs ih =>
    exact (Component.next (.root hq) path.mem ((gap_comm _ _).trans hs)).trans ih

theorem Closed.component (h : Closed S) (p : Point) : Closed (Component S p) := by
  intro r a b hne h₁ h₂ ha hb
  exact ha.next (h hne h₁ h₂ ha.mem hb.mem) ((gap_comm _ _).trans h₁)

theorem Closed.swap (h : Closed S) : Closed (fun p => S p.swap) := by
  intro r a b hne h₁ h₂ ha hb
  apply h (a := a.swap) (b := b.swap) _ _ _ ha hb
  · intro he
    exact hne (by simpa using congrArg Prod.swap he)
  · simp only [gap,Prod.swap] at h₁ ⊢;omega
  · simp only [gap,Prod.swap] at h₂ ⊢;omega

/-- A closed column copies into an adjacent column as soon as one
endpoint in the latter is known to be in S. -/
theorem Closed.copy {x x' a b : Int} (h : Closed S) (hx : (x-x').natAbs = 1)
    (col : ∀ t, Between a b t → S (x,t)) (start : S (x',a)) :
    ∀ t, Between a b t → S (x',t) := by
  intro t ht
  suffices aux : ∀ d : Nat, ∀ y, Between a b y → (y-a).natAbs ≤ d → S (x',y) from
    aux _ t ht (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro y _ hy
    rwa [show y=a by omega]
  | succ d ih =>
    intro y hbt hy
    by_cases he : y = a
    · rwa [he]
    let v := if a < y then y-1 else y+1
    have hv : Between a b v ∧ (v-a).natAbs ≤ d ∧ (y-v).natAbs = 1 := by
      unfold Between at *
      dsimp [v]
      split <;> omega
    apply h (a := (x,y)) (b := (x',v)) _ _ _ (col _ hbt) (ih _ hv.1 hv.2.1)
    · intro hh;have := (Prod.mk.inj hh).1;omega
    · simp only [gap];omega
    · simp only [gap];omega

private theorem Closed.extend_x (h : Closed S)
    (old : ∀ z, Inside p q z → S z) (hu : S u)
    (dx : (q.1-u.1).natAbs=1) (dy : q.2 = u.2) : ∀ z, Inside p u z → S z := by
  have hcol : ∀ t, Between u.2 p.2 t → S (q.1,t) := by
    intro t ht
    apply old
    simp only [Inside,Between] at *
    omega
  have hnew := h.copy dx hcol hu
  intro z hz
  by_cases he : z.1 = u.1
  · have h' := hnew z.2 (by simp only [Inside,Between] at hz ⊢;omega)
    rwa [← he] at h'
  · apply old
    simp only [Inside,Between] at hz ⊢
    omega

theorem Closed.extend (h : Closed S) (old : ∀ z, Inside p q z → S z)
    (hu : S u) (hs : gap q u = 1) : ∀ z, Inside p u z → S z := by
  unfold gap at hs
  by_cases hx : q.1 = u.1
  · have ho : ∀ z, Inside p.swap q.swap z → S z.swap := by
      intro z hz
      exact old _ ⟨hz.2,hz.1⟩
    intro z hz
    exact h.swap.extend_x ho (u := u.swap) hu (by simp only [Prod.swap];omega)
      hx z.swap ⟨hz.2,hz.1⟩
  · exact h.extend_x old hu (by omega) (by omega)

/-- A path in a closed set covers its whole rectangle after closing. -/
theorem Closed.enclose (h : Closed S) (c : Component S p q) :
    ∀ z, Inside p q z → Component S p z := by
  induction c with
  | root hp =>
    intro z hz
    simp only [Inside,Between] at hz
    rw [show z=p by apply Prod.ext <;> omega]
    exact .root hp
  | next c hu hs ih =>
    exact (h.component p).extend ih (.next c hu hs) hs

theorem Closed.rectangle (h : Closed S) (hq : Component S p q) (hu : Component S p u)
    {z : Point} (hz : Inside q u z) : Component S p z :=
  hq.trans (h.enclose (hq.symm.trans hu) z hz)

/-- A component is exactly the product of its two axial intervals. -/
theorem Closed.product (h : Closed S) (p q : Point) :
    Component S p q ↔ Component S p (q.1,p.2) ∧ Component S p (p.1,q.2) := by
  constructor
  · intro hc
    exact ⟨h.enclose hc _ (by simp only [Inside,Between];omega),
      h.enclose hc _ (by simp only [Inside,Between];omega)⟩
  · rintro ⟨ha,hb⟩
    exact h.rectangle ha hb (by simp only [Inside,Between];omega)

private theorem midway (h : gap p q = 2) : ∃ r, gap r p = 1 ∧ gap r q = 1 := by
  unfold gap at h
  by_cases hx : p.1 < q.1
  · exact ⟨(p.1+1,p.2),by simp only [gap];omega⟩
  by_cases hx' : q.1 < p.1
  · exact ⟨(p.1-1,p.2),by simp only [gap];omega⟩
  by_cases hy : p.2 < q.2
  · exact ⟨(p.1,p.2+1),by simp only [gap];omega⟩
  · exact ⟨(p.1,p.2-1),by simp only [gap];omega⟩

/-- Distinct components are separated by lattice distance at least three. -/
theorem Closed.separation (h : Closed S) (hp : S p) (hq : S q)
    (hn : ¬ Component S p q) : 3 ≤ gap p q := by
  by_cases h0 : gap p q = 0
  · have he : p = q := by unfold gap at h0;apply Prod.ext <;> omega
    exact (hn (he ▸ Component.root hp)).elim
  by_cases h1 : gap p q = 1
  · exact (hn (.next (.root hp) hq h1)).elim
  by_cases h2 : gap p q = 2
  · obtain ⟨r,hp',hq'⟩ := midway h2
    have hne : p ≠ q := by intro he;subst q;simp [gap] at h2
    have hr := h hne hp' hq' hp hq
    exact (hn (.next (.next (.root hp) hr ((gap_comm _ _).trans hp')) hq hq')).elim
  omega

theorem quiet_rectangle {s : State} (hq : Component (Quiet s) p q)
    (hu : Component (Quiet s) p u) {z : Point} (hz : Inside q u z) :
    Component (Quiet s) p z := (quiet_closed s).rectangle hq hu hz

theorem quiet_separation {s : State} (hp : Quiet s p) (hq : Quiet s q)
    (hn : ¬ Component (Quiet s) p q) : 3 ≤ gap p q :=
  (quiet_closed s).separation hp hq hn

end LangtonsAnt.Returns
