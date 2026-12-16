import QuietXor

/-!
# The common frame depends on minimum Chebyshev distance

Different points of a coordinate-parity class may be far from
the current head along different axes. It suffices to find the
time phase of one nearest witness, on *its* maximizing axis.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open HueArea (Uniform Plateau Patch Frame distance count)

def radius (s : State) (n : Nat) (p : Point) :=
  max 1 (max (distance s false n p) (distance s true n p))

structure Band (s : State) (n D : Nat) (xs : List Point) : Prop where
  nodup : xs.Nodup
  same : Uniform xs
  changed : ∀ p∈xs, s.board p≠(run s n).board p
  far : ∀ p∈xs, D≤radius s n p
  closest : ∃ p∈xs, radius s n p=D

variable {s : State} {xs : List Point} {p : Point} {n i t D : Nat}

theorem radial (h : 1<radius s n p) :
    ∃ b, distance s b n p=radius s n p := by
  unfold radius at *
  rcases Nat.le_total (distance s false n p) (distance s true n p) with hl|hl
  · exact ⟨true,by omega⟩
  exact ⟨false,by omega⟩

theorem positive (h : Band s n D xs) : 0<D := by
  obtain ⟨p,_,he⟩ := h.closest
  unfold radius at he
  omega

theorem frame (h : Band s n D xs) (hd : 1<D) : ∃ t, Frame s xs n D t := by
  obtain ⟨p,hp,he⟩ := h.closest
  obtain ⟨b,hb⟩ := radial (s:=s) (n:=n) (p:=p) (by omega)
  have hh := h.changed p hp
  have hx : Patch s b n D [p] := by
    refine ⟨by simp,by simp [Uniform],by simp [hh],by simp [hb,he],by simp [hb,he]⟩
  obtain ⟨t,hf⟩ := HueArea.frame hx
  refine ⟨t,hf.low,hf.high,?_⟩
  intro i hi
  obtain ⟨j,_,_,rfl⟩ := HueArea.contact (Nat.zero_le n) hh
  exact (HueArea.phase (h.same _ hi _ hp)).trans (hf.phase j (List.mem_cons_self ..))

theorem clear (h : Band s n D xs) (hd : 1<D) (hf : Frame s xs n D t)
    (ha : t<i) (hz : i<t+4*D) : (run s i).pos∉xs := by
  intro hp
  have hh := h.far _ hp
  obtain ⟨b,hb⟩ := radial (s:=s) (n:=n) (p:=(run s i).pos) (by omega)
  rw [←hb] at hh
  have := hf.phase i hp
  have := hf.low
  have := hf.high
  unfold distance at hh
  rcases Nat.le_total i n with hle|hle
  · have hl := Loans.leg (run s i) b (n-i)
    rw [←run_add,Nat.add_sub_of_le hle] at hl
    omega
  have hl := Loans.leg (run s n) b (i-n)
  rw [←run_add,Nat.add_sub_of_le hle] at hl
  omega

theorem center (h : Band s n D xs) :
    ∃ t, t+2*D≤n+1 ∧ Plateau (count s xs) t (4*D) xs.length := by
  by_cases hd : 1<D
  · obtain ⟨t,hf⟩ := frame h hd
    have := hf.low
    have := hf.high
    exact ⟨t,hf.high,HueArea.level h.nodup h.changed (by omega) (by omega)
      (fun _ => clear h hd hf)⟩
  obtain ⟨p,hp,_⟩ := h.closest
  obtain ⟨t,ha,_,ht⟩ := HueArea.quartet h.nodup h.same h.changed (List.ne_nil_of_mem hp)
  have := positive h
  exact ⟨t,by omega,by rwa [show 4*D=4 by omega]⟩

end LangtonsAnt.BlackCountBound.Sluice.RankArea
