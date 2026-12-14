import MoatResidues

/-!
# From distinct sites to occupation near a modular wall
-/

namespace LangtonsAnt.Picket.Time
open Mouth (times tally tally_end tally_progress tally_mono tally_le)
open Mouth.Pocket.Ten (trace rangeSize)
open Mouth.Pocket.Ten.Track (seen seen_mem seen_nodup)

noncomputable section
open scoped Classical

def Covers (s : State) (n : Nat) (xs : List Point) :=
  ∀ i, i<n → trace s i∈xs

def mass (f : Point → Int) (j : Int) := tally (fun p => f p%11=j%11)

variable {n V : Nat} {s : State} {xs : List Point} {F : Point → Prop}

theorem seen_cover (s : State) (n : Nat) : Covers s n (seen (trace s) n) :=
  fun i hi => seen_mem.mpr ⟨i,hi,rfl⟩

theorem mass_ge_hits (f : Point → Int) (j : Int) (s : State) (n : Nat) :
    hits f j s n ≤ mass f j s n := by
  let ys := (seen (trace s) n).filter fun p => decide (f p%11=j%11)
  have hd : ys.Nodup := (seen_nodup _ _).sublist List.filter_sublist
  have hs : ys ⊆ (times (fun p => f p%11=j%11) s n).map (trace s) := by
    intro p hp
    obtain ⟨hv,he⟩ := List.mem_filter.mp hp
    obtain ⟨i,hi,rfl⟩ := seen_mem.mp hv
    exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,
      @decide_eq_true _ (Classical.propDecidable _) (of_decide_eq_true he)⟩,rfl⟩
  have := hd.length_le_of_subset hs
  rw [List.length_map] at this
  exact this

theorem empty (h : ∀ i, i<n → ¬F (trace s i)) : tally F s n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold trace at h
    rw [tally_end,ih (fun i hi => h i (by omega)),ite_eq_right (h n (by omega))]

theorem witness (h : tally F s n=0) (i : Nat) (hi : i<n) : ¬F (trace s i) := by
  intro he
  have ht := tally_progress F s (show i+1≤n by omega)
  unfold trace at he
  rw [tally_end,ite_eq_left he] at ht
  omega

theorem avoid (hc : Covers s n xs) (x y : Int) :
    ∃ j : Nat, j≤xs.length ∧ tally (fun p => p=(x,y+j)) s n=0 := by
  have hm : ∃ j : Nat, j≤xs.length ∧ (x,y+j)∉xs := by
    apply Classical.byContradiction
    intro h
    have hs : List.range (xs.length+1) ⊆ xs.map (fun p => (p.2-y).toNat) := by
      intro i hi
      have hi' := List.mem_range.mp hi
      have hx : (x,y+i)∈xs := Classical.byContradiction (fun hn => h ⟨i,by omega,hn⟩)
      exact List.mem_map.mpr ⟨_,hx,by dsimp only;omega⟩
    have hh := List.nodup_range.length_le_of_subset hs
    rw [List.length_range,List.length_map] at hh
    omega
  obtain ⟨j,hj,hn⟩ := hm
  refine ⟨j,hj,empty ?_⟩
  intro i hi he
  exact hn (he ▸ hc i hi)

private theorem covered_points (hs : ∀ i, i<n → F (trace s i) → trace s i∈xs)
    (hp : ∀ p, F p → tally (fun q => q=p) s n≤V) :
    tally F s n≤xs.length*V := by
  induction xs generalizing F with
  | nil =>
    rw [empty (fun i hi h => by have := hs i hi h;contradiction)]
    exact Nat.zero_le _
  | cons p xs ih =>
    let G := fun q => F q ∧ q≠p
    have hh := ih (F:=G) (by
      intro i hi h
      exact (List.mem_cons.mp (hs i hi h.1)).resolve_left h.2)
      (fun q h => hp q h.1)
    rw [List.length_cons,Nat.succ_mul]
    by_cases h : F p
    · have ht := tally_le (f:=F) (g:=G) (h:=fun q => q=p)
        (by intro q hq;by_cases he : q=p
            · exact Or.inr he
            · exact Or.inl ⟨hq,he⟩) s n
      exact Nat.le_trans ht (Nat.add_le_add hh (hp p h))
    · have ht := tally_mono (f:=F) (g:=G)
        (fun q hq => ⟨hq,fun he => h (he ▸ hq)⟩) s n
      omega

theorem bound_points (hc : Covers s n xs)
    (hp : ∀ p, F p → tally (fun q => q=p) s n≤V) :
    tally F s n≤xs.length*V :=
  covered_points (fun i hi _ => hc i hi) hp

theorem tally_rotation (d : Direction) (F : Point → Prop) (s : State) (n : Nat) :
    tally F (rotateState d s) n=tally (fun p => F (rotatePoint d p)) s n := by
  unfold tally times
  congr 2
  funext i
  rw [rotate_run]
  rfl

theorem Covers.rotate (hc : Covers s n xs) (d : Direction) :
    Covers (rotateState d s) n (xs.map (rotatePoint d)) := by
  intro i hi
  exact List.mem_map.mpr ⟨_,hc i hi,(Bent.rotated_trace d s i).symm⟩

end
end LangtonsAnt.Picket.Time
