import NonetOnline

namespace LangtonsAnt.FreshPieces.CutSearch
open EastExcursionReplay
open Seven.Rendezvous.Online (Counts Scan observe advance)
open WideWindow.Online.Hashed (Head Extent)

/-- The board is advanced once, with a cut ledger in each quarter-turn
frame. Eager fields avoid retaining a chain of projected-map functions. -/
structure Compass where
  head : Head
  north : Counts
  east : Counts
  south : Counts
  west : Counts

def Compass.count (o : Compass) : Direction → Counts
  | .north => o.north
  | .east => o.east
  | .south => o.south
  | .west => o.west

def Compass.project (o : Compass) (r : Direction) : Scan := ⟨o.head,o.count r⟩

def Compass.init (s : FiniteState) : Compass := ⟨Head.init s,∅,∅,∅,∅⟩

def Compass.next (o : Compass) : Compass :=
  let g := o.head.step
  let upd (r : Direction) := advance (o.count r)
    (rotatePoint r o.head.pos).1 (rotatePoint r g.pos).1
  ⟨g,upd .north,upd .east,upd .south,upd .west⟩

theorem Compass.project_init (s : FiniteState) (r : Direction) :
    (Compass.init s).project r=Scan.init s := by cases r <;> rfl

theorem Compass.project_next (o : Compass) (r : Direction) :
    o.next.project r=(o.project r).next r := by cases r <;> rfl

def Compass.run (s : FiniteState) : Nat → Compass
  | 0 => Compass.init s
  | n+1 => (Compass.run s n).next

theorem Compass.project_run (s : FiniteState) (r : Direction) (n : Nat) :
    (Compass.run s n).project r=observe s r n := by
  induction n with
  | zero => exact Compass.project_init s r
  | succ n ih => rw [Compass.run,Compass.project_next,ih,observe]

def directions : List Direction := [.north,.east,.south,.west]

theorem mem_directions (r : Direction) : r∈directions := by cases r <;> decide

/-- The first successful frame at the current instant, using the fixed
tie-breaking order north, east, south, west. -/
def Compass.choose (o : Compass) (reach cap : Nat) (e : Extent) : Option Direction :=
  directions.find? (fun r => queryWith reach cap e (o.project r) r)

theorem Compass.choose_none_iff (o : Compass) (reach cap : Nat) (e : Extent) :
    o.choose reach cap e=none ↔
      ∀ r, queryWith reach cap e (o.project r) r=false := by
  unfold Compass.choose
  rw [List.find?_eq_none]
  constructor
  · intro h r
    have he := h r (mem_directions r)
    cases hb : queryWith reach cap e (o.project r) r
    · rfl
    · exact (he hb).elim
  · intro h r _ hb
    rw [h r] at hb
    contradiction

theorem Compass.choose_some {o : Compass} {reach cap : Nat} {e : Extent} {r : Direction}
    (h : o.choose reach cap e=some r) :
    queryWith reach cap e (o.project r) r=true := by
  exact List.find?_some (p:=fun d => queryWith reach cap e (o.project d) d) h

/-- The first observation returns both ingredients of its certificate,
without simulating the chosen frame a second time. -/
def findWith {α β : Type} (next : α→α) (q : α→Option β)
    (o : α) (n : Nat) : Nat → Option (Nat×β)
  | 0 => (q o).map (n,·)
  | k+1 =>
    match q o with
    | some b => some (n,b)
    | none => findWith next q (next o) (n+1) k

theorem findWith_exact {α β : Type} (next : α→α) (q : α→Option β)
    (seq : Nat→α) (hseq : ∀ n, seq (n+1)=next (seq n))
    (n k j : Nat) (b : β) :
    findWith next q (seq n) n k=some (j,b) ↔
      n≤j ∧ j≤n+k ∧ q (seq j)=some b ∧
        ∀ i, n≤i → i<j → q (seq i)=none := by
  induction k generalizing n with
  | zero =>
    cases he : q (seq n) with
    | none =>
      simp only [findWith,he,Option.map_none,reduceCtorEq,false_iff]
      rintro ⟨h₁,h₂,h₃,_⟩
      have hnj : n=j := by omega
      rw [←hnj,he] at h₃
      contradiction
    | some x =>
      simp only [findWith,he,Option.map_some,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨by omega,by omega,he,fun i h₁ h₂ => (by omega : False).elim⟩
      · rintro ⟨h₁,h₂,h₃,_⟩
        have hnj : n=j := by omega
        rw [←hnj,he] at h₃
        exact ⟨hnj,Option.some.inj h₃⟩
  | succ k ih =>
    rw [findWith]
    cases he : q (seq n) with
    | none =>
      rw [←hseq,ih]
      constructor
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        refine ⟨by omega,by omega,h₃,fun i hi hij => ?_⟩
        by_cases eq : i=n
        · simpa only [eq] using he
        · exact h₄ i (by omega) hij
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        have hj : n+1≤j := by
          by_cases eq : j=n
          · rw [eq,he] at h₃
            contradiction
          · omega
        exact ⟨hj,by omega,h₃,fun i hi hij => h₄ i (by omega) hij⟩
    | some a =>
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨by omega,by omega,he,fun i h₁ h₂ => (by omega : False).elim⟩
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        have hnj : n=j := by
          by_cases hi : n<j
          · have hp := h₄ n (by omega) hi
            rw [he] at hp
            contradiction
          · omega
        rw [←hnj,he] at h₃
        exact ⟨hnj,Option.some.inj h₃⟩

def compassSeek (reach cap : Nat) (s : FiniteState) (fuel : Nat) : Option (Nat×Direction) :=
  findWith Compass.next (fun o => o.choose reach cap (Extent.ofSeed s)) (Compass.init s) 0 fuel

theorem compassSeek_exact (reach cap : Nat) (s : FiniteState) (fuel j : Nat) (r : Direction) :
    compassSeek reach cap s fuel=some (j,r) ↔
      j≤fuel ∧ (Compass.run s j).choose reach cap (Extent.ofSeed s)=some r ∧
      ∀ i<j, ∀ d, queryWith reach cap (Extent.ofSeed s) (observe s d i) d=false := by
  unfold compassSeek
  change findWith _ _ (Compass.run s 0) 0 fuel=some (j,r) ↔ _
  rw [findWith_exact _ _ (Compass.run s) (fun _ => rfl)]
  simp only [Nat.zero_le,true_and,Nat.zero_add]
  simp only [Compass.choose_none_iff,Compass.project_run,true_implies]

theorem compassNonet_sound (s : FiniteState) (fuel j : Nat) (r : Direction)
    (h : compassSeek 27 9 s fuel=some (j,r)) :
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,2))) ∨
    (∃ T, StandardHighwayFrom s.toState T (rotatePoint (inverseRotation r) (2,-2))) := by
  have ht := (compassSeek_exact 27 9 s fuel j r).1 h
  have hh := Compass.choose_some ht.2.1
  rw [Compass.project_run] at hh
  obtain ⟨⟨hx,hf⟩,hc⟩ := (queryWith_exact 27 9 s r j).1 hh
  exact Nonet.rotated_sparse_cut r hx hf (by omega) hc

private theorem firstChoice {α : Type} (f : Nat→Option α) (n : Nat)
    (h : ∃ i≤n, ∃ x, f i=some x) :
    ∃ j≤n, ∃ b, f j=some b ∧ ∀ i<j, f i=none := by
  induction n with
  | zero =>
    obtain ⟨j,hj,b,hb⟩ := h
    have hj' : j=0 := by omega
    subst j
    exact ⟨0,by omega,b,hb,fun i hi => (by omega : False).elim⟩
  | succ n ih =>
    by_cases hw : ∃ i≤n, ∃ x, f i=some x
    · obtain ⟨j,hj,b,hb,hfirst⟩ := ih hw
      exact ⟨j,by omega,b,hb,hfirst⟩
    · obtain ⟨j,hj,b,hb⟩ := h
      have hlast : j=n+1 := by
        by_cases he : j≤n
        · exact (hw ⟨j,he,b,hb⟩).elim
        · omega
      subst j
      refine ⟨n+1,by omega,b,hb,?_⟩
      intro i hi
      cases he : f i with
      | none => rfl
      | some a => exact (hw ⟨i,by omega,a,he⟩).elim

theorem compassSeek_complete (reach cap : Nat) (s : FiniteState) (r : Direction)
    (X : Int) (fuel : Nat)
    (hx : (rotateState r s.toState).pos.1<X)
    (hf : ∀ p : Point, X≤p.1 → (rotateState r s.toState).board p=false)
    (hr : X+reach≤(run (rotateState r s.toState) fuel).pos.1)
    (hc : (eastEntries X (rotateState r s.toState) fuel).length≤cap) :
    ∃ j d, compassSeek reach cap s fuel=some (j,d) := by
  obtain ⟨i,hi,hq⟩ := witness_of_sparse_cut reach cap s r X fuel hx hf hr hc
  let f (n : Nat) := (Compass.run s n).choose reach cap (Extent.ofSeed s)
  have hn : f i≠none := by
    intro hnone
    have hbad := (Compass.choose_none_iff _ _ _ _).1 hnone r
    rw [Compass.project_run,hq] at hbad
    contradiction
  have he : ∃ b, f i=some b := by
    cases hopt : f i with
    | none => exact (hn hopt).elim
    | some b => exact ⟨b,rfl⟩
  obtain ⟨j,hj,b,hb,hfirst⟩ := firstChoice f fuel ⟨i,hi,he⟩
  refine ⟨j,b,(compassSeek_exact reach cap s fuel j b).2 ⟨hj,hb,?_⟩⟩
  intro i hi d
  have ht := (Compass.choose_none_iff _ _ _ _).1 (hfirst i hi) d
  rwa [Compass.project_run] at ht

#print axioms Compass.project_run
#print axioms compassSeek_exact
#print axioms compassNonet_sound
#print axioms compassSeek_complete

end LangtonsAnt.FreshPieces.CutSearch
