import ShuttleAll

/-!
# A 13-cell attachment

The phase-80 seed carries 24 marks on and below its landing row.
Only 13 are needed by the future trace. Deleting the other 11
removes every black point outside the five shuttle columns.
-/
namespace LangtonsAnt.Shuttle

def Visible (p : Point) : Prop := p.1<0 ∨ p.1=0 ∧ -5≤p.2

instance (p : Point) : Decidable (Visible p) := by unfold Visible;infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem visible_block :
    ∀ k : Fin 104, Visible (run anchor (80+k.val)).pos := by decide +kernel

theorem visible_future (k : Nat) : Visible (run anchor (80+k)).pos := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k<104
    · exact visible_block ⟨k,hk⟩
    · have hh : HighwayFrom anchor 0 104 (-2,-2) := highwaySeed_highway
      have hi := ih (k-104) (by omega)
      rw [show 80+k=80+(k-104)+104 by omega,(hh _ (Nat.zero_le _)).1]
      unfold Visible at hi ⊢
      simp only
      omega

def Keep (Y : Int) (p : Point) : Prop := Y<p.2 ∨ Visible (subPoint p (offset Y))

theorem keep_all (n j : Nat) : Keep (floorY n) (run (finish n) j).pos := by
  by_cases hj : j≤physicalStart n
  · left
    have hh := (control n j hj).1
    unfold withinHead at hh
    rw [floor_eq]
    omega
  · have ht : physicalStart n=splitTime n+1 := by unfold physicalStart splitTime epoch;omega
    let k := j-(splitTime n+2)
    right
    rw [show j=splitTime n+1+(k+1) by unfold k;omega,((enters n).align (k+1)).1,
      subPoint_addPoint,show 79+(k+1)=80+k by omega]
    exact visible_future k

def mini := plate.filter (fun p => decide (Visible p))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mini_check : mini.length=13 ∧ (-1,-8) ∈ mini ∧ (-3,-2) ∈ mini := by
  decide +kernel

def miniTile (Y : Int) := mini.map (addPoint (offset Y))

theorem mini_mem (Y : Int) (p : Point) :
    p ∈ miniTile Y ↔ p ∈ tile Y ∧ Visible (subPoint p (offset Y)) := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨hq,he⟩ := List.mem_filter.mp hq
    rw [subPoint_addPoint]
    exact ⟨List.mem_map.mpr ⟨q,hq,rfl⟩,of_decide_eq_true he⟩
  · rintro ⟨h,he⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [subPoint_addPoint] at he
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true he⟩,rfl⟩

def thinMarks (n : Nat) := body n ++ miniTile (floorY n)

theorem thin_nodup (n : Nat) : (thinMarks n).Nodup := by
  refine List.Nodup.sublist ?_ (marks_nodup n)
  unfold thinMarks marks miniTile tile mini
  exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ List.filter_sublist)

theorem thin_length (n : Nat) : (thinMarks n).length=10*n+38 := by
  rw [thinMarks,List.length_append,body_len,miniTile,List.length_map,mini_check.1]

theorem thin_mem (n : Nat) (p : Point) :
    p ∈ thinMarks n ↔ p ∈ marks n ∧ Keep (floorY n) p := by
  rw [thinMarks,List.mem_append,mini_mem,marks,List.mem_append,Keep]
  constructor
  · rintro (h | ⟨h,hv⟩)
    · exact ⟨Or.inl h,Or.inl ((body_mem n p).mp h).1⟩
    · exact ⟨Or.inr h,Or.inr hv⟩
  · rintro ⟨h|h,hv⟩
    · exact Or.inl h
    · have hy := ((tile_mem (floorY n) p).mp h).1
      exact Or.inr ⟨h,hv.resolve_left (by omega)⟩

def inFive (n : Nat) (p : Point) : Prop :=
  0≤p.1 ∧ p.1≤4 ∧ -(2*(n:Int)+11)≤p.2 ∧ p.2≤2*(n:Int)+4

theorem thin_bound (n : Nat) (p : Point) (h : p ∈ thinMarks n) : inFive n p := by
  obtain ⟨hm,hk⟩ := (thin_mem n p).mp h
  have hh := (exact_rectangle n).1 p hm
  unfold inFive
  rcases List.mem_append.mp hm with hb|ht
  · have := body_coords n p hb
    omega
  · have := ((tile_mem (floorY n) p).mp ht).1
    simp only [Keep,Visible,offset,subPoint] at hk
    omega

theorem right_mark (n : Nat) : (4,2*(n:Int)+4) ∈ body n := by
  have hh : flat false (4,2*n+4) = (4,2*(n:Int)+4) := by
    apply Prod.ext
    · rfl
    · change ((2*n+4:Nat):Int) = 2*(n:Int)+4
      omega
  rw [← hh,body,List.mem_append]
  left
  apply panel_marks.mpr
  refine ⟨by omega,?_⟩
  rw [upper,live,show 2*n+4=2*n+1+1+1+1 by omega,cons,cons,cons,reserve_last]
  rfl

theorem thin_rectangle (n : Nat) :
    (∀ p ∈ thinMarks n, inFive n p) ∧
    (0,2*(n:Int)+4) ∈ thinMarks n ∧ (4,2*(n:Int)+4) ∈ thinMarks n ∧
    (2,-(2*(n:Int)+11)) ∈ thinMarks n := by
  refine ⟨thin_bound n,List.mem_append.mpr (Or.inl (top_mark n)),
    List.mem_append.mpr (Or.inl (right_mark n)),?_⟩
  apply List.mem_append.mpr
  right
  refine List.mem_map.mpr ⟨(-1,-8),mini_check.2.1,?_⟩
  apply Prod.ext <;> simp only [addPoint,offset,floor_eq] <;> omega

end LangtonsAnt.Shuttle
