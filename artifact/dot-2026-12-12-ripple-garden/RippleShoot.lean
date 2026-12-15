import RippleGarden
import RipplePacked

namespace LangtonsAnt.Ripple.Garden

def inspect : Nat → Nat → Point → Direction → Bool
  | 0,_,_,_ => true
  | n+1,j,p,d =>
    let e := turn (coded (8+j)) d
    decide (p ∈ (if j<86 then black++white else (black++white)++fringe)) &&
      inspect n (j+1) (move p e) e

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem inspected : inspect 104 0 (0,0) .north = true := by decide +kernel

theorem inspect_sound {n j i : Nat}
    (h : inspect n j (run stem j).pos (run stem j).dir=true)
    (hl : j≤i) (hu : i<j+n) :
    (run stem i).pos∈(if i<86 then black++white else (black++white)++fringe) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [inspect,Bool.and_eq_true] at h
    by_cases he : j=i
    · subst j; exact of_decide_eq_true h.1
    apply ih (j:=j+1) _ (by omega) (by omega)
    have ht := h.2
    rw [code_eq,← stem_read] at ht
    exact ht

theorem block {i : Nat} (hi : i<104) :
    (run stem i).pos∈(if i<86 then black++white else (black++white)++fringe) :=
  inspect_sound (n:=104) (j:=0)
    (by rw [run_zero,stem_pos,stem_dir];exact inspected) (Nat.zero_le _) hi

def ribs : Nat → List Point
  | 0 => []
  | n+1 => fringe ++ (ribs n).map shoot

theorem ribs_size (k : Nat) : (ribs k).length=22*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ribs,List.length_append,List.length_map,ih,show fringe.length=22 from rfl]
    omega

theorem ribs_high {p : Point} {k : Nat} (h : p∈ribs k) : 2≤weight p := by
  induction k generalizing p with
  | zero => simp [ribs] at h
  | succ k ih =>
    rw [ribs,List.mem_append] at h
    rcases h with hm|hm
    · exact of_decide_eq_true (List.all_eq_true.mp fringe_high _ hm)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      have ht := ih hp
      simp only [weight,shoot] at ht ⊢
      omega

theorem envelope (k : Nat) {i : Nat} (hi : i<86+104*k) :
    (run stem i).pos ∈ (black++white)++ribs k := by
  induction k generalizing i with
  | zero =>
    have ht := block (i:=i) (by omega)
    rw [ite_eq_left (by omega : i<86)] at ht
    exact List.mem_append_left _ ht
  | succ k ih =>
    have extend {p : Point} (h : p∈(black++white)++fringe) :
        p∈(black++white)++ribs (k+1) := by
      rw [ribs]
      exact List.mem_append.mpr ((List.mem_append.mp h).imp id (List.mem_append_left _))
    by_cases he : i<104
    · apply extend
      have ht := block he
      split at ht
      · exact List.mem_append_left _ ht
      · exact ht
    · obtain ⟨j,rfl⟩ : ∃ j, i=j+104 := ⟨i-104,by omega⟩
      have h := ih (i:=j) (by omega)
      rw [(stem_highway j (Nat.zero_le _)).1]
      change shoot (run stem j).pos ∈ _
      rcases List.mem_append.mp h with hm|hm
      · exact extend (of_decide_eq_true (List.all_eq_true.mp shoot_base _ hm))
      · rw [ribs]
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩))

end LangtonsAnt.Ripple.Garden
