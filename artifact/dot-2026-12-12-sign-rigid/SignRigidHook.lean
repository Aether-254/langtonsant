import SignRigidTurn

/-!
# An eight-move detour detected by a four-step probe

After RLRRRRL, turning left closes an eight-step loop. It cannot be
a nonconsecutive return: the only interior candidate is the midpoint,
where LRR does not close a square. Thus the returned cell reads black
and forces a square at offset five. A right turn forbids that square.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

def Hook (f : Nat → Bool) : Prop :=
  f 0=false ∧ f 1=true ∧ f 2=false ∧ f 3=false ∧ f 4=false ∧ f 5=false ∧ f 6=true

variable {s : State} {t : Nat}

theorem return_eight (he : Hit s t 8) (hm : ¬Hit s t 4) : Next s t (t+8) := by
  refine ⟨by omega,Eq.symm he,?_⟩
  intro k hk hl hh
  have hc := Wall.clock hh
  have hv : k=t+4 := by omega
  rw [hv] at hh
  exact hm hh

theorem eight_toggles (he : Hit s t 8) (hm : ¬Hit s t 4) :
    readColor s (t+8)=(!readColor s t) := by
  have hx := (return_eight he hm).origin
  rw [show t+8-t=8 by omega,bit,(Delta.flip_at he).2] at hx
  cases ha : readColor s (t+8) <;> cases hb : readColor s t <;>
    simp [ha,hb] at hx ⊢

theorem hook (h : Hook (fun i => readColor s (t+i))) :
    Hit s (t+5) 4 ↔ readColor s (t+7)=true := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  rw [four]
  refine ⟨fun e => e.1.symm.trans h₆,?_⟩
  intro ht
  have he := (eight s t h₁ h₂ h₃ h₄ h₅ h₆).mpr ht
  have hm : ¬Hit s t 4 := by
    intro hq
    have hx := (four s t).mp hq
    exact Bool.noConfusion (h₁.symm.trans (hx.1.trans h₂))
  have hx := eight_toggles he hm
  rw [show readColor s t=false from h₀] at hx
  exact ⟨h₆.trans ht.symm,ht.trans hx.symm⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
