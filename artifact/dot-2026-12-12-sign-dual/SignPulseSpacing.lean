import SignPulseAliases

/-!
# Which two-sample spacings identify the phase?

The bad offsets are precisely differences, modulo 104, of
two origins where a single delay reading stays constant.
-/

namespace LangtonsAnt.SignTrace.Pulse.Decode

def Separates (g : Nat) :=
  ∀ a b, lag a=lag b → lag (a+g)=lag (b+g) → a%104=b%104

def Blocked (g : Nat) :=
  ∃ i, Flat i ∧ Flat ((i+g)%104)

variable {g a b : Nat}

theorem obstruct (h : Blocked g) : ¬Separates g := by
  obtain ⟨i,hi,hg⟩ := h
  have ht : i+1<104 := by unfold Flat at hi;omega
  have he := (adjacent i).mpr (by rwa [Nat.mod_eq_of_lt (by omega : i<104)])
  have he' := (adjacent (i+g)).mpr hg
  intro hh
  have hm := hh i (i+1) he.symm (by rw [show i+1+g=i+g+1 by omega,he'])
  omega

theorem blocked (hab : a%104<b%104) (h : lag a=lag b)
    (he : lag (a+g)=lag (b+g)) : Blocked g := by
  rw [←mod_lag a,←mod_lag b] at h
  rw [←mod_lag (a+g),←mod_lag (b+g)] at he
  have h₁ := interval hab (by omega) h
  have hf := (collision hab (by omega) h).1
  have h₂ : (a+g)%104<(b+g)%104 := by
    by_cases hp : (b+g)%104<(a+g)%104
    · have h₃ := interval hp (by omega) he.symm
      omega
    omega
  have hg := (collision h₂ (by omega) he).1
  exact ⟨a%104,hf,by rwa [show (a%104+g)%104=(a+g)%104 by omega]⟩

theorem dual : Separates g ↔ ¬Blocked g := by
  constructor
  · exact fun hs hb => obstruct hb hs
  intro hn a b h he
  by_cases hi : a%104<b%104
  · exact (hn (blocked hi h he)).elim
  by_cases hj : b%104<a%104
  · exact (hn (blocked hj h.symm he.symm)).elim
  omega

end LangtonsAnt.SignTrace.Pulse.Decode
