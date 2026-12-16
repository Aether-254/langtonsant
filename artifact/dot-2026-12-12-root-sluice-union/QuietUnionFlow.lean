import QuietUnionArea

/-!
# Lipschitz control survives moving the maximizing center

An interval edge forces the observed query hue, not membership
of the actual head in that center's selected list. The envelope
need not be unimodal. At every step, at most the queried hue
can change, and its maximum changes by at most one.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankUnion
open RangePower.Root.Phase (Hue hue part total)
open RankClip (over phase)
open RankArea (height)
noncomputable section

def tick (s : State) (e : View) (C : Hue) (start : Bool) (i : Nat) :=
  over (fun j => RankEdge.tick start e.time (phase s C)
    (height s e.time (part C e.sites) j) i) (count e C)

def allowance (s : State) (C : Hue) (i : Nat) := if hue (run s i).pos=C then 1 else 0

variable {s : State} {e : View} {E : List View}

theorem piece_balance (s : State) (e : View) (C : Hue) (i : Nat) :
    piece s e C i+tick s e C true i=piece s e C (i+1)+tick s e C false i := by
  rw [piece,piece,tick,tick,←RankClip.sum_add,←RankClip.sum_add]
  exact congrArg (fun f => over f (count e C))
    (funext (fun _ => RankEdge.pulse_balance _ _ _ _))

theorem cap (hh : Sound s e) (C : Hue) (start : Bool) (i : Nat) :
    tick s e C start i≤allowance s C i := by
  have ht := RankEdge.hue_cap hh.1 hh.2 C start i (Nat.le_refl _)
  apply Nat.le_trans ht
  unfold RankEdge.tagged RankEdge.gate allowance
  split
  · split <;> omega
  omega

theorem piece_lip (hh : Sound s e) (C : Hue) (i : Nat) :
    piece s e C i≤piece s e C (i+1)+allowance s C i ∧
    piece s e C (i+1)≤piece s e C i+allowance s C i := by
  have := piece_balance s e C i
  have := cap hh C true i
  have := cap hh C false i
  omega

theorem lower_piece (h : Valid s E) (he : e∈E) (C : Hue) (i : Nat) :
    piece s e C i≤load s E C i := by
  rw [←singleton (h _ he)]
  exact contains (single.mpr (h _ he)) h (by simp [he]) C i

theorem load_lip (h : Valid s E) (C : Hue) (i : Nat) :
    load s E C i≤load s E C (i+1)+allowance s C i ∧
    load s E C (i+1)≤load s E C i+allowance s C i := by
  by_cases he : E=[]
  · subst E
    have hz (k : Nat) : load s [] C k=0 :=
      RankEdge.empty (fun _ _ _ => rfl)
    simp [hz]
  obtain ⟨e,he',ha⟩ := maximum h he C i
  obtain ⟨u,hu,hb⟩ := maximum h he C (i+1)
  have := lower_piece h he' C (i+1)
  have := lower_piece h hu C i
  have := piece_lip (h _ he') C i
  have := piece_lip (h _ hu) C i
  omega

theorem frozen (h : Valid s E) (C : Hue) (i : Nat) (he : hue (run s i).pos≠C) :
    load s E C i=load s E C (i+1) := by
  have ht := load_lip h C i
  rw [allowance,ite_eq_right he] at ht
  omega

theorem lip (h : Valid s E) (i : Nat) :
    envelope s E i≤envelope s E (i+1)+1 ∧
    envelope s E (i+1)≤envelope s E i+1 := by
  have h₁ := load_lip h (false,false) i
  have h₂ := load_lip h (false,true) i
  have h₃ := load_lip h (true,false) i
  have h₄ := load_lip h (true,true) i
  have ht : total (fun C => allowance s C i)=1 := by
    obtain ⟨a,b,hp⟩ : ∃ a b, hue (run s i).pos=(a,b) := ⟨_,_,rfl⟩
    cases a <;> cases b <;> simp [total,allowance,hp]
  simp only [envelope,total] at ht ⊢
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankUnion
