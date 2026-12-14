import ClockCriterion

/-!
# Clear perpendicular lines reduce the test to individual costs

In particular every nonempty finite set has sharp additive visit
modulus four, regardless of the region's shape.
-/
namespace LangtonsAnt.ReadClock

private theorem transfer_line {m : Int} (f : Int → Int) (b : Int) (h : m ∣ f b)
    (hs : ∀ i, m ∣ f i + f (i+1)) (z : Int) : m ∣ f z := by
  have he := along_line (m := m) (fun i => f (b+i)) (by simpa using h) (fun i => by
    rw [show b+(i+1)=b+i+1 by omega]
    exact hs (b+i)) (z-b)
  rwa [show b+(z-b)=z by omega] at he

theorem clear_cross {m : Int} {C : Point → Int} (x₀ y₀ : Int)
    (hx : ∀ y, C (x₀,y) = 0) (hy : ∀ x, C (x,y₀) = 0) :
    SquareRule m C ↔ ∀ q, m ∣ 4 * C q := by
  constructor
  · intro h
    have hh : ∀ x y, m ∣ 4*C (x,y) + 4*C (x+1,y) := by
      intro x
      apply transfer_line (fun y => 4*C (x,y)+4*C (x+1,y)) y₀ (by simp [hy])
      intro y
      exact carry (h x y) (by omega)
    rintro ⟨x,y⟩
    exact transfer_line (fun u => 4*C (u,y)) x₀ (by simp [hx]) (fun i => hh i y) x
  · intro h
    exact necessary (torsion_clock 0 h)

/-- Boolean masks are independent of the evolving board. -/
def mask (B : Board) (q : Point) : Int := if B q then 1 else 0

def Exact (B : Board) (k : Int) : Prop :=
  SquareRule k (mask B) ∧ ∀ m, SquareRule m (mask B) → m ∣ k

theorem Exact.iff {B : Board} {k : Int} (h : Exact B k) (a m : Int) :
    (∃ W P, Additive m a (mask B) W P) ↔ m ∣ k := by
  rw [classification]
  exact ⟨h.2 m,fun hd x y => Int.dvd_trans hd (h.1 x y)⟩

theorem mask_four (B : Board) : SquareRule 4 (mask B) := by
  intro x y
  exact ⟨_,rfl⟩

theorem exact_cross {B : Board} (hb : ∃ p, B p = true) (x₀ y₀ : Int)
    (hx : ∀ y, B (x₀,y) = false) (hy : ∀ x, B (x,y₀) = false) :
    Exact B 4 := by
  obtain ⟨p,hp⟩ := hb
  refine ⟨mask_four _,?_⟩
  intro m h
  have he := (clear_cross (m := m) (C := mask B) x₀ y₀
    (fun y => by simp [mask,hx]) (fun x => by simp [mask,hy])).mp h p
  simpa [mask,hp] using he

private theorem upper (xs : List Point) : ∃ u : Int, ∀ p ∈ xs, p.1 < u ∧ p.2 < u := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons p xs ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨max u (max p.1 p.2 + 1),?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · omega
    · have := hu _ h
      omega

theorem exact_finite {B : Board} (hb : ∃ p, B p = true) (hf : FiniteSupport B) :
    Exact B 4 := by
  obtain ⟨xs,hxs⟩ := hf
  obtain ⟨u,hu⟩ := upper xs
  apply exact_cross hb u u
  · intro y
    cases h : B (u,y)
    · rfl
    · have := hu _ (hxs _ h)
      omega
  · intro x
    cases h : B (x,u)
    · rfl
    · have := hu _ (hxs _ h)
      omega

end LangtonsAnt.ReadClock
