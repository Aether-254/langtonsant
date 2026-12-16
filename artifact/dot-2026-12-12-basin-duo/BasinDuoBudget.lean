import BasinDuoMatch

/-!
# Split the cost between the two matched columns

The integer fund is in doubled units. Both members of a pair map
to their common left anchor, but neither entry of the list is
erased. A two-column charge therefore buys twelve doubled units.
-/
namespace LangtonsAnt.Basin.Duo
open Grid Flood

noncomputable def fund (s : State) (N : Nat) (W : List Int) (t : Int) : Int :=
  due (W.map (anchor s N)) t

variable {s : State} {N : Nat} {c d t x : Int} {W : List Int}

theorem fund_mono (s : State) (N : Nat) (W : List Int) (ht : x≤t) :
    fund s N W x≤fund s N W t := due_mono _ ht

theorem fund_bounds (s : State) (N : Nat) (W : List Int) (t : Int) :
    0≤fund s N W t ∧ fund s N W t≤36*W.length := by
  simpa [fund] using due_bounds (W.map (anchor s N)) t

theorem pay (hc : c∈W) (hd : d∈W) (hn : c≠d)
    (ha : anchor s N d=anchor s N c)
    (hl : t≤anchor s N c) (hr : anchor s N c<t+12) :
    fund s N W (t-2)+12≤fund s N W t := by
  have h₀ := allot_window hl hr
  unfold fund
  induction W with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.map_cons,due,due]
    by_cases h₁ : c=a
    · subst a
      have hd' : d∈cs := (List.mem_cons.mp hd).resolve_left (Ne.symm hn)
      have := due_window (W:=cs.map (anchor s N)) (List.mem_map.mpr ⟨d,hd',ha⟩) hl hr
      omega
    by_cases h₂ : d=a
    · subst a
      have hc' : c∈cs := (List.mem_cons.mp hc).resolve_left hn
      have := due_window (W:=cs.map (anchor s N)) (List.mem_map.mpr ⟨c,hc',rfl⟩) hl hr
      rw [ha]
      omega
    have := ih ((List.mem_cons.mp hc).resolve_left h₁) ((List.mem_cons.mp hd).resolve_left h₂)
    have := allot_mono (anchor s N a) (by omega : t-2≤t)
    omega

end LangtonsAnt.Basin.Duo
