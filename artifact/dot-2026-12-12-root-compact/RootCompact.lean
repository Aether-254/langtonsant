import RootGap

/-!
# Compactness at a fixed lattice point

A diagonal subsequence matches the heading and every prescribed finite
list of bits. Finite prefix tests use only the queried cells, so they
pass to this limit even when it has infinite support.
-/

namespace LangtonsAnt.RangePower.Root
noncomputable section

def Match (s t : State) (A : List Point) : Prop :=
  s.pos=t.pos ∧ s.dir=t.dir ∧ ∀ z ∈ A, s.board z = t.board z

def probes (s : State) (n : Nat) := (List.range n).map (fun i => (run s i).pos)

def Limit (S : Nat → State) (t : State) : Prop :=
  ∀ A : List Point, ∃ N, ∀ k ≥ N, Match t (S k) A

variable {s t : State} {p : Point} {c L M n : Nat}

theorem Match.visits_eq (hm : Match s t (probes s M)) (hn : n ≤ M) (p : Point) :
    visits s n p = visits t n p := by
  have hu := StripFour.replay_on_queries (n:=M) hm.1 hm.2.1 (by
    intro i hi
    exact hm.2.2 _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  unfold visits DiagonalStrip.visitTimes
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  rw [hu i (Nat.le_trans (Nat.le_of_lt (List.mem_range.mp hi)) hn)]

theorem Match.through (hm : Match s t (probes s M)) (h : Through s p c L M) :
    Through t p c L M := by
  intro i hi
  rw [← hm.visits_eq hi]
  exact h _ hi

/-- A finite board suffices for a bounded prefix, even from a general
board. The witness has support inside its own first M queried sites. -/
theorem realize (s : State) (M : Nat) :
    ∃ t, Match s t (probes s M) ∧ FiniteSupport t.board ∧
      ∀ z, t.board z = true → z ∈ probes t M := by
  let t : State := { s with board := fun z => if z ∈ probes s M then s.board z else false }
  have hm : Match s t (probes s M) :=
    ⟨rfl,rfl,fun z hz => by simp only [t,hz,↓reduceIte]⟩
  have he : ∀ z, t.board z = true → z ∈ probes s M := by
    intro z hz
    by_cases hn : z ∈ probes s M
    · exact hn
    · simp [t,hn] at hz
  refine ⟨t,hm,⟨_,he⟩,?_⟩
  intro z hz
  have hh := he z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
  have hu := StripFour.replay_on_queries (n:=M) hm.1 hm.2.1 (by
    intro j hj
    exact hm.2.2 _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))
  exact List.mem_map.mpr ⟨i,hi,(hu _ (Nat.le_of_lt (List.mem_range.mp hi))).symm⟩

private def axis (m : Nat) := (List.range (2*m+1)).map (fun i : Nat => (i : Int) - m)

private def box (m : Nat) : List Point :=
  (axis m).flatMap (fun x => (axis m).map (fun y => (x,y)))

private def depth (p : Point) := p.1.natAbs + p.2.natAbs

private theorem on_axis {x : Int} {m : Nat} (hx : x.natAbs ≤ m) : x ∈ axis m := by
  exact List.mem_map.mpr ⟨(x+m).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem inside (p : Point) : p ∈ box (depth p) := by
  exact List.mem_flatMap.mpr ⟨p.1,on_axis (Nat.le_add_right _ _),
    List.mem_map.mpr ⟨p.2,on_axis (Nat.le_add_left _ _),rfl⟩⟩

private theorem depths (A : List Point) : ∃ M, ∀ z ∈ A, depth z ≤ M := by
  induction A with
  | nil => exact ⟨0,by simp⟩
  | cons a A ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨M+depth a,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact Nat.le_add_left _ _
    · exact Nat.le_trans (hM _ hm) (Nat.le_add_right _ _)

theorem compact (S : Nat → State) (hp : ∀ i, (S i).pos=p) :
    ∃ (t : State) (a : Nat → Nat), t.pos=p ∧
      (∀ i, i ≤ a i) ∧ (∀ i, a i < a (i+1)) ∧ Limit (S ∘ a) t := by
  obtain ⟨a,ha,hb,hd,hs⟩ := Patch.Loop.snapshots (fun _ _ => 0) S box id
  let t : State := ⟨fun z => (S (a (depth z))).board z,p,(S (a 0)).dir⟩
  refine ⟨t,a,rfl,ha,fun i => by have := hb i;omega,?_⟩
  intro A
  obtain ⟨M,hM⟩ := depths A
  refine ⟨M,?_⟩
  intro k hk
  refine ⟨(hp _).symm,?_,?_⟩
  · change (S (a 0)).dir = (S (a k)).dir
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => exact ih.trans (hd k)
  · intro z hz
    have hl := Nat.le_trans (hM z hz) hk
    change (S (a (depth z))).board z = (S (a k)).board z
    clear hk
    induction k with
    | zero => rw [show depth z = 0 by omega]
    | succ k ih =>
      by_cases he : depth z=k+1
      · rw [he]
      · exact (ih (by omega)).trans ((hs k (depth z) (by omega)).2 z (inside z))

theorem Limit.forever {S : Nat → State} (ht : Limit S t)
    (h : ∀ i, Through (S i) p c L i) : Forever t p c L := by
  intro k
  obtain ⟨N,hN⟩ := ht (probes t k)
  rw [(hN (N+k) (by omega)).visits_eq (Nat.le_refl _)]
  exact h _ _ (by omega : k ≤ N+k)

theorem compact_prefixes (hc : 0 < c) (S : Nat → State)
    (h : ∀ i, Through (S i) p c L (i+1)) :
    ∃ (t : State) (a : Nat → Nat), t.pos=p ∧
      (∀ i, i ≤ a i) ∧ (∀ i, a i < a (i+1)) ∧ Limit (S ∘ a) t ∧ Forever t p c L := by
  obtain ⟨t,a,hp,ha,hb,ht⟩ := compact S (fun i => start hc (Nat.zero_lt_succ _) (h i))
  exact ⟨t,a,hp,ha,hb,ht,ht.forever
    (fun i k hk => h (a i) k (by have := ha i;omega))⟩

end
end LangtonsAnt.RangePower.Root
