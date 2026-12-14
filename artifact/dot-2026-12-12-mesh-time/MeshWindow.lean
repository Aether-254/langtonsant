import MeshLinear

/-!
# Windows: old cells or new initial ink can pay for avoiding walls

The time origin may move. In a suffix, it is enough to pay once for
each distinct cell shared with the earlier prefix and each newly
queried site black on the original board. Untouched old ink elsewhere
does not contribute.
-/

namespace LangtonsAnt.Picket.Mesh
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)

noncomputable section

def overlap (s : State) (t n : Nat) :=
  (seen (trace (run s t)) n).filter (fun p => decide (p∈seen (trace s) t))

def freshInk (s : State) (t n : Nat) :=
  (seen (trace (run s t)) n).filter (fun p => s.board p && decide (p∉seen (trace s) t))

def debit (s : State) (t n : Nat) :=
  (overlap s t n).length+(freshInk s t n).length

private theorem unchanged {p : Point} {s : State} {t : Nat} (h : p∉seen (trace s) t) :
    (run s t).board p=s.board p := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hh : p≠(run s t).pos := fun he => h (seen_mem.mpr ⟨t,by omega,he.symm⟩)
    rw [run_succ]
    change flip (run s t).board (run s t).pos p=s.board p
    rw [flip_other _ hh]
    apply ih
    intro hm
    obtain ⟨i,hi,he⟩ := seen_mem.mp hm
    exact h (seen_mem.mpr ⟨i,by omega,he⟩)

theorem window_ink (s : State) (t n : Nat) :
    (ink (run s t) n).length≤debit s t n := by
  have hd : (ink (run s t) n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  unfold debit
  rw [←List.length_append]
  apply hd.length_le_of_subset
  intro p hp
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hp
  apply List.mem_append.mpr
  by_cases h : p∈seen (trace s) t
  · exact Or.inl (List.mem_filter.mpr ⟨hm,decide_eq_true h⟩)
  · rw [unchanged h] at hb
    exact Or.inr (List.mem_filter.mpr ⟨hm,by rw [Bool.and_eq_true];exact ⟨hb,decide_eq_true h⟩⟩)

theorem debit_le {s : State} {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    (t n : Nat) : debit s t n≤rangeSize s t+seed.length := by
  have hd : (overlap s t n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  have hf : (freshInk s t n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  apply Nat.add_le_add
  · apply hd.length_le_of_subset
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · apply hf.length_le_of_subset
    intro p hp
    have hh := (List.mem_filter.mp hp).2
    rw [Bool.and_eq_true] at hh
    exact hs p hh.1

/-- K is counted only inside the window; neither the amount of time
spent on old sites before t nor the number of earlier wall visits
contributes to the bound. -/
theorem window (s : State) (t n : Nat) {D : Int → Prop} {m : Nat}
    (h : Spaced D (5+2*m)) (hm : m≤3) :
    n < deadline m (visits Prod.fst D (run s t) n) (debit s t n) ∧
    n < deadline m (visits Prod.snd D (run s t) n) (debit s t n) := by
  obtain ⟨hx,hy⟩ := paid (run s t) n h hm
  exact ⟨Nat.lt_of_lt_of_le hx (deadline_mono (Nat.le_refl _) (window_ink s t n)),
    Nat.lt_of_lt_of_le hy (deadline_mono (Nat.le_refl _) (window_ink s t n))⟩

theorem suffix {s : State} {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    {t n K m : Nat} (hm : m≤3)
    (hn : deadline m K (rangeSize s t+seed.length)≤n) :
    ∀ D, Spaced D (5+2*m) →
      K<visits Prod.fst D (run s t) n ∧ K<visits Prod.snd D (run s t) n := by
  intro D h
  have ⟨hx,hy⟩ := window s t n h hm
  have hi := debit_le hs t n
  constructor
  · exact Nat.lt_of_not_ge (fun hc => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hc hi) hn) hx)
  · exact Nat.lt_of_not_ge (fun hc => Nat.not_lt_of_ge (Nat.le_trans (deadline_mono hc hi) hn) hy)

def outside (X : Int) (W : Nat) (x : Int) := x<X ∨ X+W≤x

theorem spaced_outside (X : Int) (W : Nat) : Spaced (outside X W) (W+1) := by
  intro B
  by_cases h : B<X
  · exact ⟨B,by omega,by omega,Or.inl h⟩
  · exact ⟨B+W,by omega,by omega,Or.inr (by omega)⟩

/-- Windows outside an arbitrary strip up through width ten.
Substitute m=0,1,2,3 for widths through 4,6,8,10 respectively. -/
theorem strip (s : State) (t n : Nat) (X : Int) {W m : Nat}
    (hw : W≤4+2*m) (hm : m≤3) :
    n < (scale m*(visits Prod.fst (outside X W) (run s t) n+debit s t n+1))^(m+2) ∧
    n < (scale m*(visits Prod.snd (outside X W) (run s t) n+debit s t n+1))^(m+2) := by
  have ⟨hx,hy⟩ := window s t n ((spaced_outside X W).mono (by omega)) hm
  exact ⟨Nat.lt_of_lt_of_le hx (polynomial hm _ _),Nat.lt_of_lt_of_le hy (polynomial hm _ _)⟩

end
end LangtonsAnt.Picket.Mesh
