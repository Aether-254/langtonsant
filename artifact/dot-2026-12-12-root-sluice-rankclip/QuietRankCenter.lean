import QuietRankSlot

/-!
# Centering a homogeneous cohort

The exceptional lag 3 can only occur when the current head
itself belongs to the chosen cohort. This follows from unit
radius and the equality of both coordinate parities.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue hue same_hue)
open HueArea (count)
open RankArea (Band radius)

def Colored (C : Hue) (xs : List Point) := ∀ p∈xs, hue p=C

def Stamp (s : State) (n : Nat) (C : Hue) (xs : List Point) (h j : Nat) :=
  (∃ t, Mark (count s xs) n (phase s C) h j t) ∧
    (lag n (phase s C) h=3 → (run s n).pos∈xs ∧ n%4=phase s C)

variable {s : State} {C : Hue} {p : Point} {n i D : Nat} {xs : List Point}

theorem here (hh : radius s n p=1) (he : hue (run s n).pos=hue p) :
    (run s n).pos=p := by
  have := (same_hue _ _).mp he
  simp [radius,HueArea.distance,BoardTrace.coord] at hh
  exact Prod.ext (by omega) (by omega)

theorem short (hh : Band s n 1 xs) (hc : Colored C xs) :
    Stamp s n C xs 1 xs.length := by
  obtain ⟨p,hp,hd⟩ := hh.closest
  obtain ⟨i,_,hi,he⟩ := HueArea.contact (Nat.zero_le n) (hh.changed p hp)
  have hφ := query (s:=s) (i:=i) (C:=C) (by rw [he];exact hc _ hp)
  let t := n-1-(n-1-i)%4
  have hm : Mark (count s xs) n (phase s C) 1 xs.length t := by
    have hl : t<n := by unfold t;omega
    have hz : n≤t+4 := by unfold t;omega
    refine ⟨by decide,by omega,by omega,by unfold t;omega,?_⟩
    apply HueArea.level hh.nodup hh.changed hl hz
    intro j hj ht hq
    have := query (s:=s) (i:=j) (hc _ hq)
    unfold t at *
    omega
  refine ⟨⟨t,hm⟩,?_⟩
  intro ha
  have := (alignment hm).1
  have := hm.slot
  have ht : n%4=i%4 := by omega
  have hu : hue (run s n).pos=hue p := by
    rw [clock s n,ht,←clock s i,he]
  exact ⟨(here hd hu).symm ▸ hp,by omega⟩

theorem center (hh : Band s n D xs) (hc : Colored C xs) :
    Stamp s n C xs D xs.length := by
  by_cases hd : D=1
  · subst D
    exact short hh hc
  have := RankArea.positive hh
  obtain ⟨t,hf⟩ := RankArea.frame hh (by omega)
  obtain ⟨p,hp,_⟩ := hh.closest
  obtain ⟨i,_,_,rfl⟩ := HueArea.contact (Nat.zero_le n) (hh.changed p hp)
  have ha := hf.low
  have hz := hf.high
  have hm : Mark (count s xs) n (phase s C) D xs.length t := by
    refine ⟨by omega,by omega,hz,?_,?_⟩
    · exact (hf.phase i hp).symm.trans (query (hc _ hp))
    exact HueArea.level hh.nodup hh.changed (by omega) (by omega)
      (fun _ => RankArea.clear hh (by omega) hf)
  refine ⟨⟨t,hm⟩,?_⟩
  intro he
  have := (alignment hm).1
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankClip
