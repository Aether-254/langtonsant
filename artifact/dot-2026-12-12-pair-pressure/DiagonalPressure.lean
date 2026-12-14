import DiagonalRecord
import DiagonalUpper

/-!
# Pressure on the neighbouring pair

The two signed porch identities force marks on both western rims if maximal
traffic is followed by a fresh record. Initial colours of western cells not in
the original half-space are unrestricted.
-/
namespace LangtonsAnt.DiagonalLedger
variable {s : State} {X B : Int} {r n : Nat} {p : Point}

def darkNorth (p : Point) (q : State) : Nat :=
  if q.pos=p ∧ q.dir=.north ∧ q.board p then 1 else 0

theorem porch_turn
    (h : ∀ i, i<n → (run s i).pos=p → (run s i).dir=.north ∨ (run s i).dir=.south) :
    (tally s (outgoing p .east) n + ink (run s n) p + 4*tally s (darkNorth p) n =
      2*tally s (incoming p .north) n + tally s (outgoing p .west) n + ink s p) ∧
    (2*tally s (outgoing p .east) n + ink (run s n) p + 4*tally s (darkNorth p) n =
      3*tally s (incoming p .north) n + tally s (incoming p .south) n + ink s p) := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => h i (by omega))
    simp only [tally,run_succ s n]
    by_cases he : (run s n).pos=p
    · rcases h n (by omega) he with hd|hd <;> cases hb : (run s n).board p <;>
        simp only [incoming,ink,darkNorth,outgoing,step,he,hb,hd,flip_same,
          turn,Direction.right,Direction.left,Bool.not_true,Bool.not_false,
          Bool.false_eq_true,and_false,and_true,reduceCtorEq,↓reduceIte] at h₁ h₂ ⊢ <;> omega
    have hn := Ne.symm he
    simp only [incoming,ink,darkNorth,outgoing,step,he,flip_other _ hn,false_and,
      ↓reduceIte] at h₁ h₂ ⊢
    omega

theorem horizontal_count
    (h : ∀ i, i<n → (run s i).pos=p → (run s i).dir.horizontal=true) :
    tally s (outgoing p .north) n + tally s (outgoing p .south) n =
      tally s (incoming p .east) n + tally s (incoming p .west) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    rw [tally,tally,tally,tally]
    by_cases he : (run s n).pos=p
    · have hh := h n (by omega) he
      cases hd : (run s n).dir <;> cases hb : (run s n).board p <;>
        simp [incoming,outgoing,step,he,hb,hd,Direction.horizontal,turn,Direction.left,Direction.right] at hh ⊢ <;>
        omega
    simp [incoming,outgoing,he,ih]

theorem Passage.porch_north (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (k : Nat) (ht : (run s n).pos≠porch X B (k+1)) :
    tally s (incoming (porch X B (k+1)) .north) n + ink (run s n) (port X B k) =
      2*ink (run s n) (throat X B (k+1)) + ink (run s n) (throat X B k) := by
  have hs' : s.pos≠porch X B (k+1) := by intro e;rw [e,porch_level] at hs;omega
  have hm := outgoing_count s n (port X B k) .north
  have h₁ : move (port X B k) .north=porch X B (k+1) := by
    apply Prod.ext <;> simp [port,porch,move] <;> omega
  rw [h₁,show incoming (porch X B (k+1)) .north s=0 by simp [incoming,hs'],
    show incoming (porch X B (k+1)) .north (run s n)=0 by simp [incoming,ht],
    Nat.add_zero,Nat.add_zero] at hm
  have ha := horizontal_count (s:=s) (n:=n) (p:=port X B k)
    (fun i _ => w.pair.horizontal (port_level X B k) i)
  have hw := w.pair.west_count (port_level X B k) (w.clear _ (by simp [port,move];omega))
  rw [←next_throat] at hw
  have hv := w.pair.south_count (port_level X B k) (w.clear _ (by simp [port,move];omega))
  change _=ink (run s n) (throat X B k) at hv
  have := w.ledger k
  omega

/-- The lower pressure is exact, including its local outgoing count.
The latter is bounded by the neighbouring rim ink, even if the latter
was already black initially. -/
theorem Passage.floor_pressure (w : Passage s X B r n)
    (hs : level s.pos<2*X-B-2) (hp : (run s n).pos≠porch X B 1)
    (hl : (run s n).pos≠port (X-1) B 0) :
    ink (run s n) (porch X B 1) + ink (run s n) (throat X B 2) =
      ink (run s n) (port X B 1) + tally s (outgoing (porch X B 1) .west) n ∧
    tally s (outgoing (porch X B 1) .west) n ≤ ink (run s n) (port (X-1) B 0) ∧
    tally s (darkNorth (porch X B 1)) n=0 := by
  have hW : tally s (outgoing (porch X B 1) .west) n ≤ ink (run s n) (port (X-1) B 0) := by
    let a := port (X-1) B 0
    have he : move (porch X B 1) .west=a := by
      apply Prod.ext <;> simp [a,porch,move,port] <;> omega
    have ho := outgoing_count s n (porch X B 1) .west
    rw [he,show incoming a .west (run s n)=0 by simp [incoming,show (run s n).pos≠a from hl]] at ho
    have h₁ : tally s (incoming a .west) n≤tally s (atSite a) n := by
      apply tally_le;intro i _
      unfold incoming atSite
      split <;> split <;> first | omega | grind
    have hw : weight a=B := by simp [a,port_weight]
    have hlev : level a=2*X-B-2 := by rw [show a=port (X-1) B 0 from rfl,port_level];omega
    have hi := tally_ink (s:=s) (n:=n) (p:=a) (fun _ hi => w.rim_white hs (.inl hw) hlev hi)
    change _≤ink (run s n) a
    omega
  have hf := (porch_turn (s:=s) (p:=porch X B 1) (n:=n) (fun _ _ => w.vertical 1)).1
  have hc : ink s (porch X B 1)=0 := by
    simp [ink,w.clear _ (show X≤(porch X B 1).1 by simp [porch,move,port])]
  rw [w.porch_east,hc] at hf
  have hn := w.porch_north hs 0 hp
  have hh := w.lower
  have he := w.ledger 1
  simp only [Nat.reduceAdd,w.outer 0 (.inl rfl)] at hn he
  have := ink_le (run s n) (port (X-1) B 0)
  have := ink_le (run s n) (port X B 1)
  exact ⟨by omega,hW,by omega⟩

theorem Passage.ceiling_pressure (w : Passage s X B (r+1) n)
    (hs : level s.pos<2*X-B-2) (hp : (run s n).pos≠porch X B (r+1)) :
    ink (run s n) (porch X B (r+1)) + ink (run s n) (throat X B r) =
      ink (run s n) (port X B r) + tally s (incoming (porch X B (r+1)) .south) n ∧
    tally s (incoming (porch X B (r+1)) .south) n ≤ ink (run s n) (port (X-1) B (r+1)) := by
  have hS : tally s (incoming (porch X B (r+1)) .south) n ≤ ink (run s n) (port (X-1) B (r+1)) := by
    let a := port (X-1) B (r+1)
    have h₁ : tally s (outgoing a .south) n ≤ tally s (atSite a) n := by
      apply tally_le;intro i _
      unfold outgoing atSite
      split <;> split <;> first | omega | grind
    have hw : weight a=B+2*((r+1:Nat):Int) := port_weight _ _ _
    have hlev : level a=2*X-B-2 := by simp [a,port_level];omega
    have hi := tally_ink (s:=s) (n:=n) (p:=a) (fun _ hi => w.rim_white hs (.inr hw) hlev hi)
    have he : move a .south=porch X B (r+1) := by
      apply Prod.ext <;> simp [a,porch,move,port] <;> omega
    have ho := outgoing_count s n a .south
    have h₀ : s.pos≠porch X B (r+1) := by intro e;rw [e,porch_level] at hs;omega
    rw [he,show incoming (porch X B (r+1)) .south s=0 by simp [incoming,h₀]] at ho
    change _≤ink (run s n) a
    omega
  have hf := (porch_turn (s:=s) (p:=porch X B (r+1)) (n:=n) (fun _ _ => w.vertical (r+1))).2
  have hc : ink s (porch X B (r+1))=0 := by
    simp [ink,w.clear _ (show X≤(porch X B (r+1)).1 by simp [porch,move,port];omega)]
  rw [w.porch_east,hc,w.upper.1,w.upper.2] at hf
  have hn := w.porch_north hs r hp
  have := ink_le (run s n) (port (X-1) B (r+1))
  have := ink_le (run s n) (porch X B (r+1))
  have := ink_le (run s n) (port X B r)
  have := ink_le (run s n) (throat X B r)
  exact ⟨by omega,hS⟩

#print axioms Passage.floor_pressure
#print axioms Passage.ceiling_pressure
end LangtonsAnt.DiagonalLedger
