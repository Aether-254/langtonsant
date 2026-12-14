import DiagonalLedger

/-!
# Width-parametric capacity of two exposed diagonal layers

For an aligned strip of span 2r the terminal traffic in x−y levels L and
L+1 has at most 3r−2 east entries through level L. No bounded crossing
time, height distribution, eventual periodicity or global escape is needed.
-/
namespace LangtonsAnt.DiagonalLedger

def port (X B : Int) (i : Nat) : Point := (X+i,B-X+i)

def throat (X B : Int) (i : Nat) : Point := move (port X B i) .south

def layer (L : Int) (q : State) : Nat :=
  if level q.pos=L ∧ q.dir=.east then 1 else 0

def bounded (X B : Int) (k : Nat) (q : State) : Nat :=
  if level q.pos=2*X-B ∧ q.dir=.east ∧ B≤weight q.pos ∧
    weight q.pos≤B+2*(k:Int) then 1 else 0

def evenInk (q : State) (X B : Int) : Nat → Nat
  | 0 => ink q (port X B 0)
  | k+1 => evenInk q X B k + ink q (port X B (k+1))

def oddInk (q : State) (X B : Int) : Nat → Nat
  | 0 => 0
  | k+1 => oddInk q X B k + ink q (throat X B (k+1))

structure Passage (s : State) (X B : Int) (r n : Nat) : Prop where
  pair : Exposed s (2*X-B) n
  clear : ∀ p : Point, X ≤ p.1 → s.board p=false
  band : ∀ i, i≤n → B≤weight (run s i).pos ∧ weight (run s i).pos≤B+2*(r:Int)

variable {s : State} {X B : Int} {r n t : Nat}

theorem port_level (X B : Int) (k : Nat) : level (port X B k)=2*X-B := by
  simp [level,port];omega

theorem port_weight (X B : Int) (k : Nat) : weight (port X B k)=B+2*(k:Int) := by
  simp [weight,port];omega

theorem next_throat (X B : Int) (k : Nat) : throat X B (k+1)=move (port X B k) .east := by
  apply Prod.ext <;> simp [throat,port,move] <;> omega

theorem throat_weight (X B : Int) (k : Nat) : weight (throat X B k)=B+2*(k:Int)-1 := by
  simp [weight,throat,port,move];omega

theorem throat_level (X B : Int) (k : Nat) : level (throat X B k)=2*X-B+1 := by
  simp [level,throat,port,move];omega

theorem Passage.ledger (w : Passage s X B r n) (k : Nat) :
    tally s (incoming (port X B k) .east) n + ink (run s n) (port X B k) =
      2*ink (run s n) (throat X B k) + ink (run s n) (throat X B (k+1)) := by
  rw [next_throat]
  apply (w.pair.port (port_level X B k) ?_ ?_ ?_).1
  all_goals apply w.clear; simp [port,move];omega

private theorem Passage.ends (w : Passage s X B r n) {i : Nat} (hi : i<n)
    (k : Nat) (he : (run s i).pos=port X B k) :
    (run s i).dir=.east → 0<k := by
  intro hd
  cases i with
  | zero =>
    have h := w.pair.start
    rw [run_zero] at he
    rw [he,port_level] at h
    omega
  | succ i =>
    have h := (w.band i (by omega)).1
    have hm : move (run s i).pos (run s (i+1)).dir=port X B k := he
    rw [hd] at hm
    have hw := port_weight X B k
    rw [←hm] at hw
    simp only [move,weight] at h hw
    omega

private theorem Passage.roof (w : Passage s X B r n) {i : Nat}
    (hi : i<n) (he : (run s i).pos=port X B r) :
    (run s i).dir=.east ∧ (run s i).board (port X B r)=false := by
  have hd : (run s i).dir=.east := by
    have hh := w.pair.horizontal (port_level X B r) i he
    cases i with
    | zero =>
      have h := w.pair.start
      rw [run_zero] at he
      rw [he,port_level] at h
      omega
    | succ i =>
      have h := (w.band i (by omega)).2
      have hm : move (run s i).pos (run s (i+1)).dir=port X B r := he
      have hw := port_weight X B r
      rw [←hm] at hw
      cases hx : (run s (i+1)).dir <;> rw [hx] at hh hw <;>
        simp only [move,weight,Direction.horizontal] at hh h hw <;>
        first | contradiction | rfl | omega
  refine ⟨hd,?_⟩
  have h := (w.band (i+1) hi).2
  have hw := port_weight X B r
  cases hb : (run s i).board (port X B r) with
  | false => rfl
  | true =>
    simp [step,he,hd,hb,turn,Direction.left,move,weight] at h
    unfold weight at hw
    omega

theorem Passage.zero (w : Passage s X B r n) :
    tally s (incoming (port X B 0) .east) n=0 := by
  have h : tally s (incoming (port X B 0) .east) n = tally s (fun _ => 0) n := by
    apply tally_congr;intro i hi
    apply ite_eq_right
    rintro ⟨he,hd⟩
    have := w.ends hi 0 he hd;omega
  rw [h]
  clear h w
  induction n <;> simp_all [tally]

theorem Passage.outer (w : Passage s X B r n) (k : Nat) (hout : k=0 ∨ r<k) :
    ink (run s n) (throat X B k)=0 := by
  have fresh : s.board (throat X B k)=false := w.clear _ (by simp [throat,port,move];omega)
  rw [←w.pair.front_ink (throat_level X B k) fresh]
  have aux (m : Nat) (hm : m≤n) : tally s (atSite (throat X B k)) m=0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hn : (run s m).pos≠throat X B k := by
        intro he
        have h := w.band m (by omega)
        rw [he,throat_weight] at h
        omega
      rw [tally,ih (by omega)]
      simp [atSite,hn]
  exact aux n (Nat.le_refl _)

theorem Passage.lower (w : Passage s X B r n) :
    ink (run s n) (port X B 0) = ink (run s n) (throat X B 1) := by
  have h := w.ledger 0
  rw [w.zero,w.outer 0 (.inl rfl),show (0:Nat)+1=1 by rfl] at h
  omega

theorem Passage.upper (w : Passage s X B r n) :
    tally s (incoming (port X B r) .east) n = ink (run s n) (port X B r) ∧
    ink (run s n) (port X B r) = ink (run s n) (throat X B r) := by
  have eq : tally s (incoming (port X B r) .east) n = tally s (atSite (port X B r)) n := by
    apply tally_congr;intro i hi
    by_cases he : (run s i).pos=port X B r
    · simp [incoming,atSite,he,(w.roof hi he).1]
    simp [incoming,atSite,he]
  have h := tally_ink (s:=s) (n:=n) (p:=port X B r) (fun _ hi he => (w.roof hi he).2)
  have hc : ink s (port X B r)=0 := by
    have fresh := w.clear _ (show X≤(port X B r).1 by simp [port];omega)
    simp only [ink,fresh,Bool.false_eq_true,↓reduceIte]
  have hl := w.ledger r
  rw [w.outer (r+1) (.inr (by omega))] at hl
  omega

private theorem bounded_zero (q : State) (X B : Int) :
    bounded X B 0 q = incoming (port X B 0) .east q := by
  unfold bounded incoming
  have h : q.pos=port X B 0 ↔ level q.pos=2*X-B ∧ weight q.pos=B := by
    simp [port,level,weight,Prod.ext_iff];omega
  simp only [h]
  by_cases he : q.dir=.east
  · simp only [he,and_true,true_and]
    split <;> split <;> first | rfl | omega
  simp [he]

private theorem bounded_step (q : State) (X B : Int) (k : Nat) :
    bounded X B (k+1) q = bounded X B k q + incoming (port X B (k+1)) .east q := by
  unfold bounded incoming
  have h : q.pos=port X B (k+1) ↔
      level q.pos=2*X-B ∧ weight q.pos=B+2*((k+1:Nat):Int) := by
    simp [port,level,weight,Prod.ext_iff];omega
  simp only [h]
  by_cases he : q.dir=.east
  · simp only [he,and_true,true_and,level,weight]
    split <;> split <;> split <;> omega
  simp [he]

theorem bounded_succ (s : State) (X B : Int) (n k : Nat) :
    tally s (bounded X B (k+1)) n =
      tally s (bounded X B k) n + tally s (incoming (port X B (k+1)) .east) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,tally,bounded_step,ih]
    omega

theorem Passage.bounded_zero (w : Passage s X B r n) :
    tally s (bounded X B 0) n=0 := by
  rw [tally_congr (g:=incoming (port X B 0) .east)
    (fun i _ => DiagonalLedger.bounded_zero (run s i) X B)]
  exact w.zero

theorem Passage.total (w : Passage s X B r n) :
    tally s (layer (2*X-B)) n=tally s (bounded X B r) n := by
  apply tally_congr;intro i hi
  have h := w.band i (by omega)
  simp [layer,bounded,h.1,h.2]

theorem Passage.balance (w : Passage s X B r n) :
    tally s (layer (2*X-B)) n + evenInk (run s n) X B r =
      3*oddInk (run s n) X B r := by
  have h (k : Nat) :
      tally s (bounded X B k) n + evenInk (run s n) X B k =
        3*oddInk (run s n) X B k + ink (run s n) (throat X B (k+1)) := by
    induction k with
    | zero => rw [w.bounded_zero,evenInk,oddInk,w.lower]
    | succ k ih =>
      have := w.ledger (k+1)
      rw [bounded_succ,evenInk,oddInk]
      omega
  rw [w.total,h,w.outer (r+1) (.inr (by omega)),Nat.add_zero]

theorem Passage.interior (w : Passage s X B r n) (k : Nat) :
    tally s (bounded X B k) n≤3*k ∧
    (tally s (bounded X B k) n=3*k ↔
      ∀ i, 1≤i → i≤k → tally s (incoming (port X B i) .east) n=3) := by
  induction k with
  | zero => rw [w.bounded_zero];simp;intros;omega
  | succ k ih =>
    rw [bounded_succ]
    have hl := w.ledger (k+1)
    have := ink_le (run s n) (throat X B (k+1))
    have := ink_le (run s n) (throat X B (k+1+1))
    refine ⟨by omega,?_⟩
    constructor
    · intro he i hi hk
      rcases Nat.eq_or_lt_of_le hk with h|h
      · subst i;omega
      exact ih.2.mp (by omega) i hi (by omega)
    · intro he
      have := ih.2.mpr (fun i hi hk => he i hi (by omega))
      have := he (k+1) (by omega) (by omega)
      omega

/-- Equality is purely a necessary endpoint shape; no realizability is asserted. -/
def Full (q : State) (X B : Int) (r : Nat) : Prop :=
  ink q (port X B 0)=1 ∧ ink q (port X B r)=1 ∧
  (∀ i, 1≤i → i≤r → ink q (throat X B i)=1) ∧
  (∀ i, 1≤i → i<r → ink q (port X B i)=0)

theorem Passage.capacity (w : Passage s X B r n) (hr : 0<r) :
    tally s (layer (2*X-B)) n≤3*r-2 ∧
    (tally s (layer (2*X-B)) n=3*r-2 ↔ Full (run s n) X B r) := by
  obtain ⟨k,hr'⟩ : ∃ k : Nat, r=k+1 := ⟨r-1,by omega⟩
  subst r
  rw [w.total,bounded_succ]
  have h := w.interior k
  have hu := w.upper
  have hub := ink_le (run s n) (port X B (k+1))
  refine ⟨by omega,?_⟩
  constructor
  · intro he
    have ht := h.2.mp (by omega)
    have hy (i : Nat) (hi : 1≤i) (hk : i≤k) :
        ink (run s n) (throat X B i)=1 ∧ ink (run s n) (port X B i)=0 := by
      have := ht i hi hk
      have := w.ledger i
      have := ink_le (run s n) (throat X B i)
      have := ink_le (run s n) (throat X B (i+1))
      omega
    have ho (i : Nat) (hi : 1≤i) (hk : i≤k+1) : ink (run s n) (throat X B i)=1 := by
      rcases Nat.eq_or_lt_of_le hk with hi'|hi'
      · subst i;omega
      exact (hy i hi (by omega)).1
    exact ⟨w.lower.trans (ho 1 (by omega) (by omega)),by omega,ho,
      fun i hi hk => (hy i hi (by omega)).2⟩
  · rintro ⟨_,ht,ho,hz⟩
    have hh := h.2.mpr (by
      intro i hi hi'
      have := ho i hi (by omega)
      have := ho (i+1) (by omega) (by omega)
      have := hz i hi (by omega)
      have := w.ledger i
      omega)
    omega

theorem Passage.span14 (w : Passage s X B 7 n) :
    tally s (layer (2*X-B)) n≤19 ∧
    (tally s (layer (2*X-B)) n=19 ↔ Full (run s n) X B 7) :=
  w.capacity (by decide)

#print axioms Passage.ledger
#print axioms Passage.balance
#print axioms Passage.capacity
#print axioms Passage.span14
end LangtonsAnt.DiagonalLedger
