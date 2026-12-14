import TenBudget

/-!
# Distinct leaks outside an adaptively positioned axial cross

A cross is the union of ten consecutive columns and ten consecutive
rows. Leakage here counts distinct queried cells, not visits. An
arbitrary cover by lists suffices in the finite-window inequalities.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten
open AxialTen.Certified (aligned)
open Local (beyond)

def exteriorCross (X Y : Int) (p : Point) : Prop :=
  (p.1<X ∨ X+10≤p.1) ∧ (p.2<Y ∨ Y+10≤p.2)

def leakCells (X Y : Int) (s : State) (n : Nat) : List Point :=
  (((List.range n).map fun i => (run s i).pos).filter fun p =>
    decide ((p.1<X ∨ X+10≤p.1) ∧ (p.2<Y ∨ Y+10≤p.2))).eraseDups

variable {X Y : Int} {s : State} {n i j : Nat}
    {rows : List Int} {ink cells : List Point}

theorem leak_mem (hi : i<n) (hx : exteriorCross X Y (run s i).pos) :
    (run s i).pos ∈ leakCells X Y s n :=
  List.mem_eraseDups.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,decide_eq_true hx⟩)

/-- Cover every paid row except the start. The terminal position is
included in the span but need not itself be charged. -/
theorem full_span
    (hc : ∀ t, t<n → (run s t).pos.2≠s.pos.2 → paid X 10 s t →
      (run s t).pos.2∈rows)
    (hi : i≤n) (hj : j≤n) :
    (run s i).pos.2 ≤ (run s j).pos.2 + 20*rows.length + 41 := by
  let Y := min (run s i).pos.2 (run s j).pos.2
  have ht : Cover X Y 10 s n rows := fun t h _ => hc t h
  obtain ⟨B,_,he⟩ := spread aligned (by decide) ht
  have := he i hi (by unfold Y;omega)
  have := he j hj (by unfold Y;omega)
  omega

/-- Only rows of initially black queried cells and exterior queries
need be covered, plus the ten horizontal rows themselves. -/
theorem cross_height
    (hs : ∀ p, s.board p=true → p∈ink)
    (hc : ∀ t, t<n → exteriorCross X Y (run s t).pos → (run s t).pos.2∈rows)
    (hi : i≤n) (hj : j≤n) :
    (run s i).pos.2 ≤ (run s j).pos.2 + 20*(ink.length+rows.length) + 241 := by
  let strip := (List.range 10).map fun k : Nat => Y+(k:Int)
  let cover := ink.map Prod.snd ++ rows ++ strip
  have hl : cover.length=ink.length+rows.length+10 := by simp [cover,strip,Nat.add_assoc]
  have hpay : ∀ t, t<n → (run s t).pos.2≠s.pos.2 → paid X 10 s t →
      (run s t).pos.2∈cover := by
    intro t ht _ hp
    rcases hp with hx|hb
    · by_cases hy : (run s t).pos.2<Y ∨ Y+10≤(run s t).pos.2
      · have h := hc t ht ⟨by unfold beyond at hx;omega,hy⟩
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
      · apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨((run s t).pos.2-Y).toNat,
          List.mem_range.mpr (by omega),by omega⟩
    · have hh : (run s t).pos.2∈ink.map Prod.snd := List.mem_map.mpr ⟨_,hs _ hb,rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hh)))
  have := full_span hpay hi hj
  omega

theorem cross_width
    (hs : ∀ p, s.board p=true → p∈ink)
    (hc : ∀ t, t<n → exteriorCross X Y (run s t).pos → (run s t).pos.1∈rows)
    (hi : i≤n) (hj : j≤n) :
    (run s i).pos.1 ≤ (run s j).pos.1 + 20*(ink.length+rows.length) + 241 := by
  have hrot : ∀ p, (rotateState .west s).board p=true →
      p∈ink.map (rotatePoint .west) := by
    intro p hp
    have h := hs (rotatePoint .east p) hp
    exact List.mem_map.mpr ⟨_,h,by simp [rotatePoint]⟩
  have hcov : ∀ t, t<n → exteriorCross (-Y-9) X (run (rotateState .west s) t).pos →
      (run (rotateState .west s) t).pos.2∈rows := by
    intro t ht
    rw [rotate_run]
    simp only [exteriorCross,rotateState,rotatePoint]
    intro h
    exact hc t ht (by unfold exteriorCross;omega)
  have h := cross_height hrot hcov hi hj
  rw [rotate_run,rotate_run,List.length_map] at h
  exact h

theorem cross_span (hs : ∀ p, s.board p=true → p∈ink)
    (hc : ∀ t, t<n → exteriorCross X Y (run s t).pos → (run s t).pos∈cells)
    (hi : i≤n) (hj : j≤n) :
    (run s i).pos.1 ≤ (run s j).pos.1 + 20*(ink.length+cells.length) + 241 ∧
    (run s i).pos.2 ≤ (run s j).pos.2 + 20*(ink.length+cells.length) + 241 := by
  have hx := cross_width (rows:=cells.map Prod.fst) (X:=X) (Y:=Y) hs
    (fun t ht h => List.mem_map.mpr ⟨_,hc t ht h,rfl⟩) hi hj
  have hy := cross_height (rows:=cells.map Prod.snd) (X:=X) (Y:=Y) hs
    (fun t ht h => List.mem_map.mpr ⟨_,hc t ht h,rfl⟩) hi hj
  rw [List.length_map] at hx hy
  exact ⟨hx,hy⟩

end LangtonsAnt.Mouth.Pocket.Ten
