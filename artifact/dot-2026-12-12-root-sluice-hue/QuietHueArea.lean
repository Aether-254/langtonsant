import QuietHueFrame

/-!
# Space-time Hamming area from a snapshot

On a fixed coordinate-parity class the area attributable to m
simultaneous differences is at least 4m². If their nearest axial
distance is D>0, it is at least 4m(D+m−1). The reference is
always the initial board, not a moving previous snapshot.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueArea
open Tubes (area)

def tariff (m D : Nat) := 4*m*(D+(m-1))

variable {s : State} {b : Bool} {xs : List Point} {n D t a z : Nat}

theorem exact_frame (h : Patch s b n D xs) (hd : 0<D) (hf : Frame s xs n D t) :
    4*(xs.length-1)≤t ∧
      tariff xs.length D≤area (count s xs) (t-4*(xs.length-1)+1)
        (t+4*D+4*(xs.length-1)+1) := by
  have ht := full (slow s h.nodup h.same) (by omega : 0<4*D) (plateau h hd hf)
  have he : tariff xs.length D=xs.length*(4*D+4*(xs.length-1)) := by
    rw [tariff,←Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm xs.length 4]
  rwa [he]

theorem estimate (h : Patch s b n D xs) (hd : 0<D)
    (ha : a≤n-(2*D+4*(xs.length-1))) (hz : n+2*D+4*(xs.length-1)+2≤z) :
    tariff xs.length D≤area (count s xs) a z := by
  obtain ⟨t,hf⟩ := frame h
  obtain ⟨ht,he⟩ := exact_frame h hd hf
  have := hf.low
  have := hf.high
  exact Nat.le_trans he (Tubes.subwindow _ (by omega) (by omega) (by omega))

theorem depth_bound (h : Patch s b n D xs) (hd : 0<D) :
    4*xs.length+2*D≤n+5 ∧
      4*xs.length*(D+xs.length-1)≤area (count s xs)
        (n-(2*D+4*(xs.length-1))) (n+2*D+4*(xs.length-1)+2) := by
  obtain ⟨t,hf⟩ := frame h
  have := (exact_frame h hd hf).1
  have := hf.high
  obtain ⟨p,hp,_⟩ := h.closest
  have := List.length_pos_iff.mpr (List.ne_nil_of_mem hp)
  refine ⟨by omega,?_⟩
  rw [show D+xs.length-1=D+(xs.length-1) by omega]
  exact estimate h hd (Nat.le_refl _) (Nat.le_refl _)

theorem quartet (hd : xs.Nodup) (hu : Uniform xs)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) (he : xs≠[]) :
    ∃ t, t<n ∧ n≤t+4 ∧ Plateau (count s xs) t 4 xs.length := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil xs he
  obtain ⟨i,_,hi,rfl⟩ := contact (Nat.zero_le n) (hb p hp)
  let t := n-1-(n-1-i)%4
  have hl : t<n := by unfold t;omega
  have hh : n≤t+4 := by unfold t;omega
  refine ⟨t,hl,hh,level hd hb hl hh ?_⟩
  intro j hj ht hm
  have := phase (s:=s) (i:=j) (j:=i) (hu _ hm _ hp)
  unfold t at *
  omega

theorem square (hd : xs.Nodup) (hu : Uniform xs)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*xs.length≤n+3 ∧
      4*xs.length*xs.length≤area (count s xs) (n+1-4*xs.length) (n+4*xs.length) := by
  by_cases he : xs=[]
  · simp [he]
  have hp := List.length_pos_iff.mpr he
  obtain ⟨t,ha,hz,ht⟩ := quartet hd hu hb he
  obtain ⟨hl,hc⟩ := full (slow s hd hu) (by decide : 0<4) ht
  rw [show 4+4*(xs.length-1)=4*xs.length by omega,
    ←Nat.mul_assoc,Nat.mul_comm xs.length 4] at hc
  exact ⟨by omega,Nat.le_trans hc (Tubes.subwindow _ (by omega) (by omega) (by omega))⟩

end LangtonsAnt.BlackCountBound.Sluice.HueArea
