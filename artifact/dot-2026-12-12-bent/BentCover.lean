import BentSpan

/-!
# Finite support budget for arbitrary bent regions
-/

namespace LangtonsAnt.Bent
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_nodup seen_mem)

/-- There need not be any adjacency within a row. -/
def Seats (W : Nat) (S : Point → Prop) : Prop :=
  ∃ seats : Int → List Int,
    (∀ y, (seats y).length≤W) ∧ (∀ p, S p → p.1∈seats p.2)

variable {R W n : Nat} {S : Point → Prop} {s : State}

theorem seats_of_interval {F : Int → Int}
    (h : ∀ p, S p → F p.2≤p.1 ∧ p.1<F p.2+W) : Seats W S := by
  refine ⟨fun y => (List.range W).map (fun i : Nat => F y+i),by simp,?_⟩
  intro p hp
  have := h p hp
  exact List.mem_map.mpr ⟨(p.1-F p.2).toNat,List.mem_range.mpr (by omega),by omega⟩

private def sheet (seats : Int → List Int) (Y : Int) (H : Nat) : List Point :=
  (List.range H).flatMap fun j : Nat => (seats (Y+j)).map fun x => (x,Y+j)

private theorem sheet_card {seats : Int → List Int} (h : ∀ y, (seats y).length≤W)
    (Y : Int) (H : Nat) : (sheet seats Y H).length ≤ W*H := by
  unfold sheet
  induction H with
  | zero => simp
  | succ H ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,Nat.mul_succ]
    apply Nat.add_le_add ih
    simpa using h (Y+H)

private theorem sheet_mem {seats : Int → List Int} {q : Point} {Y : Int} {H : Nat}
    (hx : q.1∈seats q.2) (hl : Y≤q.2) (hu : q.2<Y+H) :
    q∈sheet seats Y H := by
  apply List.mem_flatMap.mpr
  refine ⟨(q.2-Y).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show Y+((q.2-Y).toNat:Int)=q.2 by omega]
  exact List.mem_map.mpr ⟨q.1,hx,rfl⟩

theorem range_cover (hw : Windows R S) (hc : Seats W S) (leaks seeds : List Point)
    (he : ∀ i, i<n → ¬ S (trace s i) → trace s i∈leaks)
    (hi : ∀ i, i<n → S (trace s i) → s.board (trace s i)=true → trace s i∈seeds) :
    rangeSize s n ≤ W*R*(leaks.length+seeds.length+2)+W+leaks.length := by
  let rows := (leaks++seeds).map Prod.snd
  obtain ⟨Y,hY⟩ := row_span (s:=s) (n:=n) hw rows (by
    intro i hit hp
    apply List.mem_map.mpr
    refine ⟨trace s i,List.mem_append.mpr ?_,rfl⟩
    by_cases h : S (trace s i)
    · exact Or.inr (hi i hit h (Or.resolve_left hp (by intro hn;exact hn h)))
    · exact Or.inl (he i hit h))
  obtain ⟨seats,hlen,hs⟩ := hc
  let H := R*(rows.length+2)+1
  have hsub : seen (trace s) n ⊆ sheet seats Y H ++ leaks := by
    intro p hp
    obtain ⟨i,hit,rfl⟩ := seen_mem.mp hp
    apply List.mem_append.mpr
    by_cases h : S (trace s i)
    · have := hY i (by omega)
      exact Or.inl (sheet_mem (hs _ h) this.1 this.2)
    · exact Or.inr (he i hit h)
  have hl := (seen_nodup _ _).length_le_of_subset hsub
  rw [List.length_append] at hl
  have := Nat.le_trans hl (Nat.add_le_add_right (sheet_card hlen Y H) leaks.length)
  simp only [H,rows,List.length_map,List.length_append] at this
  rw [Nat.mul_succ W,←Nat.mul_assoc] at this
  exact this

noncomputable section
open scoped Classical

def exterior (S : Point → Prop) (s : State) (n : Nat) : List Point :=
  (seen (trace s) n).filter (fun p => decide (¬ S p))

def ink (S : Point → Prop) (s : State) (n : Nat) : List Point :=
  (seen (trace s) n).filter (fun p => decide (S p ∧ s.board p=true))

theorem ink_le {seed : List Point} (hs : ∀ p, s.board p=true → p∈seed)
    (S : Point → Prop) (n : Nat) : (ink S s n).length≤seed.length := by
  have hd : (ink S s n).Nodup := (seen_nodup _ _).sublist List.filter_sublist
  apply hd.length_le_of_subset
  intro p hp
  exact hs p (of_decide_eq_true (List.mem_filter.mp hp).2).2

theorem local_bound (s : State) (n : Nat) (hw : Windows R S) (hc : Seats W S) :
    rangeSize s n ≤ W*R*((exterior S s n).length+(ink S s n).length+2)+W+
      (exterior S s n).length := by
  apply range_cover hw hc
  · intro i hit he
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true he⟩
  · intro i hit hv hb
    exact List.mem_filter.mpr ⟨seen_mem.mpr ⟨i,hit,rfl⟩,decide_eq_true ⟨hv,hb⟩⟩

end
end LangtonsAnt.Bent
