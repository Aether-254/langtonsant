import SignLocalLine

/-!
# Persistent offsets form a strict order on the phases

The endpoints are phase labels, not absolute sites. Distinct positive
offsets into the same endpoint phase would force equal-phase repetitions
in the common late tail and hence bounded motion.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

def Arc (s : State) (P r t : Nat) := ∃ d, Line s P r d ∧ (r+d)%P=t

variable {s : State} {P r t u d e : Nat}

theorem Line.ends (h : Line s P r d) : (r+d)%P≠r := by
  intro he
  have hh : (r+d)%P=r%P := he.trans (Nat.mod_eq_of_lt h.1).symm
  have hu := Nat.sub_mod_eq_zero_of_mod_eq hh
  rw [Nat.add_sub_cancel_left] at hu
  exact h.off hu

theorem Line.plus (h : Line s P r d) (g : Line s P ((r+d)%P) e) :
    Line s P r (d+e) := by
  obtain ⟨hr,hd,B,hb⟩ := h
  obtain ⟨_,_,C,hc⟩ := g
  refine ⟨hr,by omega,max B C,?_⟩
  intro i hi hm
  have hu := hb i (by omega) hm
  have hv := hc (i+d) (by omega)
    (Nat.add_mod_eq_add_mod_right _ (hm.trans (Nat.mod_eq_of_lt hr).symm))
  rw [Hit,Delta.Same,←Nat.add_assoc]
  exact Eq.trans hv hu

theorem apart (h : Line s P r d) (g : Line s P r e) (hd : d<e) : (r+d)%P≠(r+e)%P := by
  intro he
  have hm := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  rw [show r+e-(r+d)=e-d by omega] at hm
  obtain ⟨hr,_,B,hb⟩ := h
  obtain ⟨_,_,C,hc⟩ := g
  obtain ⟨i,hi,hx⟩ := point hr (max B C)
  apply Blink.trapped_pair (s:=s) (i:=i+d) (by omega) hm
  intro b hh
  have hy := (Blink.shift i hh).trans hx
  rw [show i+d+b=i+b+d by omega,show i+d+(e-d)+b=i+b+e by omega]
  exact Eq.trans (hb _ (by omega) hy) (Eq.symm (hc _ (by omega) hy))

theorem offset (h : Line s P r d) (g : Line s P r e)
    (he : (r+d)%P=(r+e)%P) : d=e := by
  by_cases hl : d<e
  · exact (apart h g hl he).elim
  by_cases hr : e<d
  · exact (apart g h hr he.symm).elim
  omega

theorem Arc.irrefl (h : Arc s P r r) : False := by
  obtain ⟨_,hl,he⟩ := h
  exact hl.ends he

theorem Arc.trans (h : Arc s P r t) (g : Arc s P t u) : Arc s P r u := by
  obtain ⟨d,hd,rfl⟩ := h
  obtain ⟨e,he,rfl⟩ := g
  refine ⟨_,hd.plus he,?_⟩
  rw [←Nat.add_assoc]
  exact Nat.add_mod_eq_add_mod_right _ (Nat.mod_mod _ _).symm

theorem Arc.asymm (h : Arc s P r t) (g : Arc s P t r) : False := (h.trans g).irrefl

theorem Arc.bounds (h : Arc s P r t) : r<P ∧ t<P ∧ r≠t := by
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨hd.1,Nat.mod_lt _ (by have := hd.1;omega),Ne.symm hd.ends⟩

theorem Arc.color (h : Arc s P r t) {q : Nat} (hq : q∣P) (h4 : q∣4) :
    r%q=t%q := by
  obtain ⟨d,hd,rfl⟩ := h
  rw [Nat.mod_mod_of_dvd _ hq]
  exact (Blink.shift r (Nat.dvd_trans h4 (Nat.dvd_of_mod_eq_zero hd.clock))).symm

end LangtonsAnt.SignTrace.Grid.Local
