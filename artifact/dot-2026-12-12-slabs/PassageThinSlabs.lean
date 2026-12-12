import PassageSlabs

/-!
# Bounded northeast-chain extent in a crossed block

The condition concerns the observed positions, not their multiplicities.
In each selected vertical slab choose a sign. Comparable pairs in that
northeast or southeast order have bounded taxicab separation. This
includes bounded-thickness tubes with any strict, nonzero descending
or ascending slope. No straight reference line is needed, and nothing
is required beyond the slab or after its first crossing.
-/
namespace LangtonsAnt.FinitePassage
open DiagonalStrip EastExcursionReplay

/-- A bound for visits before a finite horizon. One possible endpoint
visit is reserved at each step because a charged visit can occur one tick
later than its source. -/
def coneCost : Nat → Nat
  | 0 => 0
  | d+1 => 4 * coneCost d + 4

/-- The indicated diagonal row of northeast descendants of p is unvisited
at all times strictly before N. -/
def FreeCap (s : State) (N : Nat) (p : Point) (d : Nat) : Prop :=
  ∀ j < N, p.1 ≤ (run s j).pos.1 → p.2 ≤ (run s j).pos.2 →
    weight (run s j).pos ≠ weight p + d

theorem cone_visit_bound {s : State} {N d : Nat} {p : Point} (h : FreeCap s N p d) :
    (visitTimes s p N).length ≤ coneCost d := by
  induction d generalizing p with
  | zero =>
    have he : visitTimes s p N = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨hj',hp⟩ := mem_visitTimes.mp hj
      have hc := h j hj'
      rw [hp] at hc
      exact hc (Int.le_refl _) (Int.le_refl _) (by simp)
    simp [he]
  | succ d ih =>
    have hn : FreeCap s N (move p .north) d := by
      intro j hj h₁ h₂ he
      simp only [move,weight] at h₁ h₂ he
      apply h j hj h₁ (by omega)
      unfold weight
      omega
    have he : FreeCap s N (move p .east) d := by
      intro j hj h₁ h₂ he
      simp only [move,weight] at h₁ h₂ he
      apply h j hj (by omega) h₂
      unfold weight
      omega
    have h₁ := ih hn
    have h₂ := ih he
    cases N with
    | zero => simp [visitTimes]
    | succ n =>
      have hc := bad_visits_charge s p n
      have hv := visits_le_twice_color_add_one s p (!upperColor s p) n
      have heq : (visitTimes s p (n+1)).length = (visitTimes s p n).length +
          (if (run s n).pos = p then 1 else 0) := by
        by_cases hp : (run s n).pos = p <;> simp [visitTimes,List.range_succ,hp]
      rw [heq,coneCost]
      split <;> omega

/-- false is the northeast order; true is the southeast order. A
quarter-turn preserves the ant rule in both cases. -/
def coneRotation (b : Bool) : Direction := if b then .west else .north

def project (b : Bool) (p : Point) : Point := rotatePoint (coneRotation b) p

def precedes (b : Bool) (p q : Point) : Prop :=
  (project b p).1 ≤ (project b q).1 ∧ (project b p).2 ≤ (project b q).2

theorem precedes_x {b : Bool} {p q : Point} (h : precedes b p q) : p.1 ≤ q.1 := by
  cases b <;> simp [precedes,project,coneRotation,rotatePoint] at h <;> omega

def Thin (s : State) (A B : Int) (b : Bool) (H N : Nat) : Prop :=
  ∀ i < N, ∀ j < N, A ≤ (run s i).pos.1 → (run s j).pos.1 < B →
    precedes b (run s i).pos (run s j).pos →
    weight (project b (run s j).pos) ≤ weight (project b (run s i).pos) + H

theorem Thin.shorten {s : State} {A B : Int} {b : Bool} {H N n : Nat}
    (h : Thin s A B b H N) (hn : n ≤ N) : Thin s A B b H n :=
  fun i hi j hj => h i (by omega) j (by omega)

/-- The two omitted band inequalities in Thin follow from comparability. -/
theorem Thin.vertical {s : State} {A B X : Int} {b : Bool} {H N : Nat}
    (h : Thin s A B b H N) (ha : A ≤ X) (hb : X < B)
    {i j : Nat} (hi : i < N) (hj : j < N)
    (hxi : (run s i).pos.1 = X) (hxj : (run s j).pos.1 = X) :
    weight (run s i).pos ≤ weight (run s j).pos + H := by
  have h₁ := h i hi j hj (by omega) (by omega)
  have h₂ := h j hj i hi (by omega) (by omega)
  cases b <;>
    simp [precedes,project,coneRotation,rotatePoint,weight,hxi,hxj] at h₁ h₂ ⊢ <;> omega

theorem visit_rotate (s : State) (r : Direction) (p : Point) (N : Nat) :
    visitTimes (rotateState r s) (rotatePoint r p) N = visitTimes s p N := by
  unfold visitTimes
  apply congrArg (fun f : Nat → Bool => (List.range N).filter f)
  funext j
  rw [rotate_run]
  have hi : rotatePoint r (run s j).pos = rotatePoint r p ↔ (run s j).pos = p := by
    refine ⟨fun h => ?_,fun h => by rw [h]⟩
    simpa using congrArg (rotatePoint (inverseRotation r)) h
  simp only [rotateState,hi]

/-- At a first-reaching horizon, no extra point outside the east edge can
supply a northeast (or southeast) charge. A point west of the slab cannot
supply one either. -/
theorem Thin.cell_bound {s : State} {A B : Int} {b : Bool} {H N : Nat}
    (h : Thin s A B b H N) (he : ∀ j < N, (run s j).pos.1 < B)
    (p : Point) (ha : A ≤ p.1) :
    (visitTimes s p N).length ≤ coneCost (H+1) := by
  by_cases huv : visitTimes s p N = []
  · simp [huv]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ huv
  obtain ⟨hi',hp⟩ := mem_visitTimes.mp hi
  rw [← visit_rotate s (coneRotation b) p N]
  apply cone_visit_bound
  intro j hj
  rw [rotate_run]
  intro h₁ h₂ h₃
  have hc : precedes b (run s i).pos (run s j).pos := by
    rw [hp]; exact ⟨h₁,h₂⟩
  have hh := h i hi' j hj (by rwa [hp]) (he j hj) hc
  rw [hp] at hh
  change weight (project b (run s j).pos) = weight (project b p) + ((H+1 : Nat) : Int) at h₃
  omega

private theorem length_flat_bound {α β : Type} (xs : List α) (f : α → List β)
    (K : Nat) (h : ∀ x ∈ xs, (f x).length ≤ K) :
    (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem hits_length (s : State) (X : Int) (N : Nat) :
    hits s X N = (columnTimes s X N).length := by
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold hits at *
    rw [mass,ih]
    by_cases hx : (run s n).pos.1 = X
    · simp [columnTimes, List.range_succ, hx]
    · simp [columnTimes, List.range_succ, hx,Ne.symm hx]

def thinCost (H : Nat) : Nat := (2*H+1) * coneCost (H+1)

theorem Thin.column_bound {s : State} {A B : Int} {b : Bool} {H N : Nat}
    (h : Thin s A B b H N) (he : ∀ j < N, (run s j).pos.1 < B)
    (X : Int) (ha : A ≤ X) (hb : X < B) : hits s X N ≤ thinCost H := by
  rw [hits_length]
  by_cases hx : columnTimes s X N = []
  · simp [hx]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hx
  obtain ⟨hi',hxi⟩ := mem_columnTimes.mp hi
  let L := weight (run s i).pos-H
  let xs := sectionCells L (2*H) X
  have hsub : columnTimes s X N ⊆ xs.flatMap (fun p => visitTimes s p N) := by
    intro j hj
    obtain ⟨hj',hxj⟩ := mem_columnTimes.mp hj
    have h₁ := h.vertical ha hb hi' hj' hxi hxj
    have h₂ := h.vertical ha hb hj' hi' hxj hxi
    refine List.mem_flatMap.mpr ⟨(run s j).pos,sectionCells_mem_iff.mpr
      ⟨hxj,?_,?_⟩,mem_visitTimes.mpr ⟨hj',rfl⟩⟩ <;> dsimp [L] <;> omega
  have hn : (columnTimes s X N).Nodup := List.filter_sublist.nodup List.nodup_range
  apply Nat.le_trans (hn.length_le_of_subset hsub)
  have hflat := length_flat_bound xs (fun p => visitTimes s p N) (coneCost (H+1)) (by
    intro p hp
    have hxp := (sectionCells_mem_iff.mp hp).1
    exact h.cell_bound he p (by omega))
  simpa only [xs,sectionCells,List.length_map,List.length_range,thinCost] using hflat

theorem band_ceiling {s : State} {N D : Nat} {B : Int} (L : Nat) (A : Int)
    (hab : A + L = B)
    (hh : ∀ q, A ≤ q → q < B → hits s q N ≤ D) :
    band s A B N ≤ L * D := by
  induction L generalizing A with
  | zero =>
    have hz : A = B := by omega
    rw [hz,Nat.zero_mul]
    clear hh hab hz
    induction N with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      unfold band at *
      rw [mass,ite_eq_right (by simp)]
      simpa only [Nat.add_zero] using ih
  | succ L ih =>
    rw [band_split s (by omega : A < B) N, Nat.succ_mul]
    have h₁ := hh A (by omega) (by omega)
    have h₂ := ih (A+1) (by omega) (fun q hq hq' => hh q (by omega) hq')
    omega

/-- Neither straightness of the slab trace nor any global tube is assumed.
The sign, slab origin, and observation time may all vary with the slab. -/
def ThinSlabs (s : State) : Prop :=
  ∃ H : Nat, ∀ U : Nat, ∃ (A : Int) (L N : Nat) (b : Bool), U ≤ L ∧ s.pos.1 ≤ A ∧
    A+2*L ≤ (run s N).pos.1 ∧ Thin s A (A+2*L) b H N

theorem cheap_of_thin {s : State} (h : ThinSlabs s) : CheapSlabs s := by
  obtain ⟨H,hH⟩ := h
  refine ⟨2*thinCost H,fun U => ?_⟩
  obtain ⟨A,L,N,b,hL,h₀,he,ht⟩ := hH U
  let B := A+2*(L:Int)
  obtain ⟨m,hm,hb,hmn⟩ := least_witness (fun j => B ≤ (run s j).pos.1) N he
  have hthin := ht.shorten hm
  have hmass := band_ceiling (s := s) (D := thinCost H) (N := m) (B := B)
    (2*L) A (by dsimp [B]) (hthin.column_bound (fun j hj => by have := hmn j hj; omega))
  refine ⟨A,L,m,hL,h₀,hb,?_⟩
  rw [Nat.mul_right_comm 2 (thinCost H) L]
  exact hmass

theorem periodic_of_thin_slabs {s : State} (hf : FiniteSupport s.board)
    (h : ThinSlabs s) : PeriodicTail s := periodic_of_cheap_slabs hf (cheap_of_thin h)

#print axioms cone_visit_bound
#print axioms Thin.cell_bound
#print axioms Thin.column_bound
#print axioms cheap_of_thin
#print axioms periodic_of_thin_slabs
end LangtonsAnt.FinitePassage

