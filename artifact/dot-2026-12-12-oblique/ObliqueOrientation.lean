import ObliqueGrid

/-! A distant rising pair forces the same orientation on every
larger interval. Distant falling and rising pairs cannot coexist. -/

namespace LangtonsAnt.Oblique

variable {u v : Nat → Int} {D i j k l : Nat} {s : State}

theorem Grid.extend_right (h : Grid u v D) (hg : u i + threshold D < u j)
    (hs : v i ≤ v j) (hk : u j ≤ u k) : v i < v k := by
  obtain ⟨n,hn⟩ := Int.le.dest hk
  induction n generalizing k with
  | zero =>
    have h₀ := h.gap hg
    have h₁ := h.column k j (by omega)
    omega
  | succ n ih =>
    obtain ⟨a,b,ha,hb,he⟩ := h.edge (u k - 1) (i := j) (j := k) (by omega) (by omega)
    have hv := ih (k := a) (by omega) (by omega)
    have h₀ := h.gap (i := i) (j := a) (by omega)
    have h₁ := h.column k b (by omega)
    omega

theorem Grid.extend (h : Grid u v D) (hg : u i + threshold D < u j)
    (hs : v i ≤ v j) (hk : u k ≤ u i) (hl : u j ≤ u l) : v k < v l := by
  have hh := h.swap.negate.swap.negate
  have ha : -v j < -v k := hh.extend_right (i := j) (j := i) (k := k)
    (by omega) (by omega) (by omega)
  exact h.extend_right (i := k) (j := j) (by omega) (by omega) hl

theorem Grid.order (h : Grid u v D) (hg : u i + threshold D < u j)
    (hs : v i ≤ v j) (hk : u k + threshold D < u l) : v k < v l := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,ha,ha'⟩ : ∃ a, u a ≤ u i ∧ u a ≤ u k := by
    rcases Int.le_total (u i) (u k) with he | he
    · exact ⟨i,Int.le_refl _,he⟩
    · exact ⟨k,he,Int.le_refl _⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b, u j ≤ u b ∧ u l ≤ u b := by
    rcases Int.le_total (u j) (u l) with he | he
    · exact ⟨l,he,Int.le_refl _⟩
    · exact ⟨j,Int.le_refl _,he⟩
  have h₀ := h.extend hg hs ha hb
  have h₁ : -v a < -v b := h.negate.extend hk (by omega) ha' hb'
  omega

def Inverted (u v : Nat → Int) (D : Nat) :=
  ∀ i j, u i ≤ u j → v i ≤ v j →
    u j - u i ≤ (threshold D : Int) ∧ v j - v i ≤ (threshold D : Int)

theorem Grid.inverted (h : Grid u v D) (hu : u i + threshold D < u j)
    (hv : v j + threshold D < v i) : Inverted u v D := by
  intro k l hk hl
  constructor
  · by_cases hx : u k + threshold D < u l
    · have he : -v k < -v l := h.negate.order hu (by omega) hx
      omega
    · omega
  · by_cases hx : v k + threshold D < v l
    · have he : -u k < -u l := h.swap.negate.order hv (by omega) hx
      omega
    · omega

theorem box_escape (s : State) (M : Nat) :
    ∃ i, x s i + M < x s 0 ∨ x s 0 + M < x s i ∨ y s i + M < y s 0 ∨ y s 0 + M < y s i := by
  let l := x s 0 - M
  let b := y s 0 - M
  let xs := List.range (2*M+1)
  let ps := xs.flatMap (fun i : Nat => xs.map (fun j : Nat => (l+i,b+j)))
  obtain ⟨i,hi⟩ := escapes_finite_set s ps
  refine ⟨i,?_⟩
  apply Classical.byContradiction
  intro hn
  apply hi
  apply List.mem_flatMap.mpr
  refine ⟨(x s i - l).toNat, List.mem_range.mpr (by unfold l; omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨(y s i - b).toNat,List.mem_range.mpr (by unfold b; omega), ?_⟩
  apply Prod.ext
  · change l + ↑(x s i-l).toNat = x s i
    unfold l
    omega
  · change b + ↑(y s i-b).toNat = y s i
    unfold b
    omega

theorem Chords.distant (h : Chords s D) (n : Nat) :
    ∃ i j, x s i + n < x s j ∧ (y s i + n < y s j ∨ y s j + n < y s i) := by
  obtain ⟨i,hi⟩ := box_escape s (n + spread D n)
  have hx : x s i + n < x s 0 ∨ x s 0 + n < x s i := by
    apply Classical.byContradiction
    intro he
    have ha := h.grid.close n (i := 0) (j := i) (by omega) (by omega)
    have hb := h.grid.close n (i := i) (j := 0) (by omega) (by omega)
    omega
  have hy : y s i + n < y s 0 ∨ y s 0 + n < y s i := by
    apply Classical.byContradiction
    intro he
    have ha := h.grid.swap.close n (i := 0) (j := i) (by omega) (by omega)
    have hb := h.grid.swap.close n (i := i) (j := 0) (by omega) (by omega)
    omega
  rcases hx with he | he
  · exact ⟨i,0,he,hy⟩
  · exact ⟨0,i,he,hy.symm⟩

def chordWidth (D : Nat) := 2 * threshold D

theorem cone_of_inverted (h : Inverted (x s) (y s) D) : Cone s 0 (chordWidth D) := by
  intro p q hp hq hn
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  have hh := h i j hn.1 hn.2
  unfold x y at hh
  simp only [cost, Int.natCast_zero, Int.zero_add, Int.one_mul, chordWidth]
  omega

theorem Chords.orientation (h : Chords s D) :
    Cone s 0 (chordWidth D) ∨ Cone (rotateState .east s) 0 (chordWidth D) := by
  obtain ⟨i,j,hx,hy | hy⟩ := h.distant (threshold D)
  · right
    apply cone_of_inverted
    have he := h.grid.swap.negate.inverted (i := i) (j := j) hy (by omega)
    have ha : x (rotateState .east s) = y s := by funext i; unfold x y; rw [rotate_run]; rfl
    have hb : y (rotateState .east s) = fun i => -x s i := by
      funext i; unfold x y; rw [rotate_run]; rfl
    rw [ha,hb]
    exact he
  · exact .inl (cone_of_inverted (h.grid.inverted hx hy))

end LangtonsAnt.Oblique
