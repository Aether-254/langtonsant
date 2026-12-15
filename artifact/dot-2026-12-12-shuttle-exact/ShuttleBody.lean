import ShuttleExit
import ShuttlePanel

/-!
# The initial body and the fresh lower half-plane

The two panels can be cut at their exact row counts. They encode
every black point strictly above the splice and no others.
-/
namespace LangtonsAnt.Shuttle

def flat (v : Bool) (z : Slot) := cell v z.2 z.1

theorem flat_inj (v : Bool) (z z' : Slot) (h : flat v z = flat v z') : z=z' := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext
  · apply Fin.ext
    simp only [flat,cell] at hx
    omega
  · cases v <;> simp [flat,cell,height] at hy <;> omega

def panelMarks (v : Bool) (r : Ray) (m : Nat) := (panel r m).map (flat v)

theorem panel_marks {v : Bool} {r : Ray} {m : Nat} {i : Port} {j : Nat} :
    flat v (i,j) ∈ panelMarks v r m ↔ j<m ∧ r j i = true := by
  rw [← panel_mem]
  constructor
  · intro he
    obtain ⟨z,hz,hp⟩ := List.mem_map.mp he
    rwa [← flat_inj v _ _ hp]
  · exact fun h => List.mem_map.mpr ⟨_,h,rfl⟩

theorem front (n j : Nat) (i : Port) :
    (finish n).board (flat false (i,j)) = upper n j i := by
  have h := (opening n).above j i
  rw [Int.zero_add] at h
  change (finish n).board (flat false (i,j)) = (upper n j i != false) at h
  simpa using h

theorem back (n j : Nat) (i : Port) :
    (finish n).board (flat true (i,j)) = lower n j i := by
  have h := (opening n).below j i
  change (finish n).board (flat true (i,j)) = (lower n j i != false) at h
  simpa using h

theorem upper_white (n j : Nat) (i : Port) (hj : 2*n+5 ≤ j) : upper n j i=false := by
  let k := j-(2*n+5)
  rw [upper,live,show j=k+2*(n+1)+1+1+1 by unfold k;omega,cons,cons,cons,reserve_tail]
  simp [white,mask]

theorem reserve_last (n : Nat) : reserve (n+1) white (2*n+1)=mask 23 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega,reserve,cons,cons,ih]

theorem lower_gate (n : Nat) (p : Point) (hy : p.2≤floorY n) :
    (finish n).board p = (gate (floorY n)).board p := by
  by_cases hx : 0 ≤ p.1 ∧ p.1 ≤ 4
  · let i : Port := ⟨p.1.toNat,by omega⟩
    let k := (floorY n - p.2).toNat
    have he : flat true (i,k+2*n+4)=p := by
      apply Prod.ext
      · change (p.1.toNat:Int)=p.1
        omega
      · change -1-((k+2*n+4:Nat):Int)=p.2
        unfold k
        rw [floor_eq] at hy ⊢
        omega
    have hf : cell true (stopRow n+1+k) i=p := by
      apply Prod.ext
      · change (p.1.toNat:Int)=p.1
        omega
      · change -1-(stopRow n+1+(k:Int))=p.2
        unfold k
        unfold floorY at hy ⊢
        omega
    have hb := back n (k+2*n+4) i
    rw [he,lower,invert,live,
      show k+2*n+4=k+2*n+1+1+1+1 by omega,cons,cons,cons,cons,
      reserve_tail,gateRay,hf,Bool.not_not] at hb
    exact hb
  · simp only [finish,ite_eq_right hx,ite_eq_left hy]

def body (n : Nat) :=
  panelMarks false (upper n) (2*n+5) ++ panelMarks true (lower n) (2*n+4)

theorem body_coords (n : Nat) (p : Point) (h : p ∈ body n) :
    0 ≤ p.1 ∧ p.1 ≤ 4 ∧ floorY n < p.2 ∧ p.2 ≤ 2*(n:Int)+4 ∧ (finish n).board p=true := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨⟨i,j⟩,hh,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,hb⟩ := (panel_mem _ _ i j).mp hh
    rw [front,hb]
    simp [flat,cell,height,floor_eq]
    omega
  · obtain ⟨⟨i,j⟩,hh,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,hb⟩ := (panel_mem _ _ i j).mp hh
    rw [back,hb]
    simp [flat,cell,height,floor_eq]
    omega

theorem body_mem (n : Nat) (p : Point) :
    p ∈ body n ↔ floorY n < p.2 ∧ (finish n).board p=true := by
  constructor
  · intro hp
    have hh := body_coords n p hp
    exact ⟨hh.2.2.1,hh.2.2.2.2⟩
  · rintro ⟨hy,hb⟩
    have hx : 0 ≤ p.1 ∧ p.1 ≤ 4 := by
      apply Classical.byContradiction
      intro hn
      simp only [finish,ite_eq_right hn,ite_eq_right (Int.not_le.mpr hy)] at hb
      contradiction
    let i : Port := ⟨p.1.toNat,by omega⟩
    apply List.mem_append.mpr
    by_cases h : 0 ≤ p.2
    · left
      let j := p.2.toNat
      have he : flat false (i,j)=p := by
        apply Prod.ext
        · change (p.1.toNat:Int)=p.1
          omega
        · change (j:Int)=p.2
          unfold j
          omega
      rw [← he,front] at hb
      rw [← he,panel_marks]
      exact ⟨Nat.lt_of_not_ge (fun hl => by rw [upper_white _ _ _ hl] at hb;contradiction),hb⟩
    · right
      let j := (-1-p.2).toNat
      have he : flat true (i,j)=p := by
        apply Prod.ext
        · change (p.1.toNat:Int)=p.1
          omega
        · change -1-(j:Int)=p.2
          unfold j
          omega
      rw [← he,back] at hb
      rw [← he,panel_marks]
      rw [floor_eq] at hy
      exact ⟨by unfold j;omega,hb⟩

theorem body_len (n : Nat) : (body n).length=10*n+25 := by
  rw [body,List.length_append,panelMarks,panelMarks,List.length_map,List.length_map,
    upper,lower,upper_len,lower_len]
  omega

theorem body_nodup (n : Nat) : (body n).Nodup := by
  rw [body,List.nodup_append]
  refine ⟨injective_list (panel_nodup _ _) _ (flat_inj _),
    injective_list (panel_nodup _ _) _ (flat_inj _),?_⟩
  intro p hp q hq he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq
  have hh := congrArg Prod.snd he
  simp [flat,cell,height] at hh <;> omega

theorem top_mark (n : Nat) : (0,2*(n:Int)+4) ∈ body n := by
  have hh : flat false (0,2*n+4) = (0,2*(n:Int)+4) := by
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

end LangtonsAnt.Shuttle
