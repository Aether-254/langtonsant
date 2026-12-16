import SignPulseRank

/-!
# Eight plateaus and the finite checks they require

A core snapshot certificate has an upper barrier on all black
sites and a black witness for the final query before that barrier.
-/

namespace LangtonsAnt.SignTrace.Pulse

def cut (i : Nat) : Nat :=
  if i≤10 then 183 else if i≤14 then 182 else if i=15 then 183
  else if i≤24 then 184 else if i≤32 then 185 else if i=33 then 285
  else if i=34 then 286 else 287

def Good (i : Nat) (g : FiniteState) : Prop :=
  182≤cut i ∧ cut i≤287 ∧ pos (cut i-1)∈g.black ∧
    ∀ q∈g.black, rank q≤cut i

instance (i : Nat) (g : FiniteState) : Decidable (Good i g) := by
  unfold Good;infer_instance

def walk : Nat → Nat → FiniteState → Bool
  | 0,_,_ => true
  | n+1,i,g => decide (Good i g) && walk n (i+1) g.step

def Cover (i k : Nat) :=
  182≤i+k*104 → min (i+k*104+1) 288≤rank (point i k)

instance (i k : Nat) : Decidable (Cover i k) := by unfold Cover;infer_instance

theorem walk_sound {s : FiniteState} {n i : Nat} (h : walk n i (s.run i)=true) :
    ∀ t, i≤t → t<i+n → Good t (s.run t) := by
  induction n generalizing i with
  | zero => intro t ht hn;omega
  | succ n ih =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at h
    intro t ht hn
    by_cases he : i=t
    · exact he ▸ h.1
    exact ih (i:=i+1) h.2 _ (by omega) (by omega)

theorem cover_sound (h : ∀ i : Fin 104, ∀ k : Fin 4, Cover i.val k.val)
    (j : Nat) (hj : 182≤j) : min (j+1) 288≤rank (pos j) := by
  have hi : j%104<104 := Nat.mod_lt _ (by decide)
  by_cases hk : j/104<4
  · have hs : Cover (j%104) (j/104) := h ⟨_,hi⟩ ⟨_,hk⟩
    unfold Cover at hs
    rw [Nat.mul_comm,Nat.mod_add_div] at hs
    exact hs hj
  rw [pos,far _ _ hi (by omega)]
  omega

end LangtonsAnt.SignTrace.Pulse
