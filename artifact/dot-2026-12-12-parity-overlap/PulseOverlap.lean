import LastPortal

/-!
# A parity-sensitive overlap bound

For two binary periodic words of periods 2p and 2q consider
the length-2q window weights of the first word. The p starts
of either parity have the same total weight q times the weight
of one 2p block. This counting argument needs no coprimality.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse

abbrev Tape := Nat → Nat

def mass (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => mass x n + x n

def win (x : Tape) (i n : Nat) := mass (fun j => x (i+j)) n

def stripe (x : Tape) (d q p : Nat) := mass (fun i => win x (d+2*i) (2*q)) p

def Repeats (x : Tape) (n : Nat) : Prop := ∀ i, x (i+n)=x i

def Matches (x y : Tape) (n : Nat) : Prop := ∀ i, i<n → x i=y i

variable {x y : Tape} {i d n p q P Q : Nat}

theorem constant (h : ∀ j, j<n → x j=d) : mass x n=n*d := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,h n (by omega),ih (fun j hj => h j (by omega)),Nat.succ_mul]

theorem one (x : Tape) (i n : Nat) :
    win x i (n+1)=win x i n+x (i+n) := rfl

theorem pair (x : Tape) (i n : Nat) :
    win x i (n+2)=win x i n+win x (i+n) 2 := by
  change win x i n+x (i+n)+x (i+(n+1)) =
    win x i n+(0+x (i+n)+x (i+n+1))
  rw [←Nat.add_assoc i]
  omega

theorem slide (x : Tape) (i n : Nat) :
    win x (i+1) n+x i=win x i n+x (i+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [one,one,show i+1+n=i+(n+1) by omega]
    omega

theorem rotated (hp : Repeats x P) (i : Nat) : win x i P=win x 0 P := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := slide x i P
    rw [hp,ih] at h
    exact Nat.add_right_cancel h

theorem lift (hp : Repeats x P) (i n : Nat) : win x (i+P) n=win x i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [one,one,ih,show i+P+n=i+n+P by omega,hp]

theorem share (hy : Repeats y Q) (he : Matches x y n) (hi : i+Q≤n) :
    win x i Q=win y 0 Q := by
  have h (k : Nat) (hk : k≤Q) : win x i k=win y i k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [one,one,ih (by omega),he _ (by omega)]
  exact (h Q (Nat.le_refl _)).trans (rotated hy _)

theorem stair (x : Tape) (d q p : Nat) :
    stripe x d q (p+1)=stripe x d q p+win x (d+2*p) (2*q) := rfl

theorem grow (x : Tape) (d q p : Nat) :
    stripe x d (q+1) p=stripe x d q p+win x (d+2*q) (2*p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [stair,stair,ih,Nat.mul_succ 2 p,Nat.mul_succ 2 q,
      pair x (d+2*p) (2*q),pair x (d+2*q) (2*p),
      show d+2*p+2*q=d+2*q+2*p by omega]
    omega

theorem weave (hp : Repeats x (2*p)) (d q : Nat) :
    stripe x d q p=q*win x 0 (2*p) := by
  induction q with
  | zero =>
    have he : stripe x d 0 p=p*0 := constant (fun _ _ => rfl)
    rw [he,Nat.mul_zero,Nat.zero_mul]
  | succ q ih =>
    rw [grow,ih,rotated hp (d+2*q),Nat.succ_mul q]

theorem missing (hp : Repeats x (2*p)) (hq : Repeats y (2*q)) (he : Matches x y n)
    (hn : 2*p+2*q≤n+3) (hl : 2≤p) (d : Nat) (hd : d≤1) :
    q*win x 0 (2*p)=(p-1)*win y 0 (2*q)+win x (d+2*(p-1)) (2*q) := by
  have h := stair x d q (p-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p),weave hp] at h
  have hs : stripe x d q (p-1)=(p-1)*win y 0 (2*q) :=
    constant (fun i hi => share hq he (by omega : d+2*i+2*q≤n))
  rwa [hs] at h

#print axioms slide
#print axioms rotated
#print axioms weave
#print axioms missing
end LangtonsAnt.Oblique.Clock.Pulse

/-!
# The two missing weights

For starts up to 2p−3 the whole comparison window is observed.
The final even and odd starts have equal weights by the stripe
identity. Their common deviation from the observed weight is
even, yet one horizontal slide can change a binary sum by at
most one. Thus there is no deviation.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse

variable {x y : Tape} {i d n p q P Q : Nat}

theorem all_starts (hx : Repeats x (2*p)) (hy : Repeats y (2*q)) (he : Matches x y n)
    (hn : 2*p+2*q≤n+3) (hl : 2≤p)
    (hu : ∀ i, x i≤1) (hg : win x 0 (2*p)%2=p%2) (hh : win y 0 (2*q)%2=q%2)
    (i : Nat) : win x i (2*q)=win y 0 (2*q) := by
  have h₀ := missing hx hy he hn hl 0 (by decide)
  have h₁ := missing hx hy he hn hl 1 (by decide)
  have hpar : q*win x 0 (2*p)%2=p*win y 0 (2*q)%2 := by
    rw [Nat.mul_mod q _ 2,Nat.mul_mod p _ 2,hg,hh,Nat.mul_comm (q%2)]
  have hb : p*win y 0 (2*q)=(p-1)*win y 0 (2*q)+win y 0 (2*q) := by
    rw [←Nat.succ_mul,show (p-1).succ=p by omega]
  have hw := slide x (2*p-3) (2*q)
  rw [share hy he (by omega : 2*p-3+2*q≤n),
    show 2*p-3+1=0+2*(p-1) by omega] at hw
  have ha := hu (2*p-3)
  have hd := hu (2*p-3+2*q)
  have last (d : Nat) (h : d≤1) :
      win x (d+2*(p-1)) (2*q)=win y 0 (2*q) := by
    have : d=0 ∨ d=1 := by omega
    rcases this with rfl|rfl <;> omega
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<2*p
    · by_cases h' : i≤2*p-3
      · exact share hy he (by omega)
      · rw [show i=i-2*(p-1)+2*(p-1) by omega]
        exact last _ (by omega)
    · rw [show i=i-2*p+2*p by omega,lift hx]
      exact ih _ (by omega)

theorem inherit_period (hx : Repeats x (2*p)) (hy : Repeats y (2*q)) (he : Matches x y n)
    (hn : 2*p+2*q≤n+3) (hl : 2≤p)
    (hu : ∀ i, x i≤1) (hg : win x 0 (2*p)%2=p%2) (hh : win y 0 (2*q)%2=q%2) :
    Repeats x (2*q) := by
  intro i
  have hs := slide x i (2*q)
  have ha := all_starts hx hy he hn hl hu hg hh
  rw [ha,ha] at hs
  omega

theorem common (hx : Repeats x Q) (hy : Repeats y Q) (he : Matches x y n)
    (hn : Q≤n) (hq : 0<Q) (i : Nat) : x i=y i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<Q
    · exact he i (by omega)
    · rw [show i=i-Q+Q by omega,hx,hy]
      exact ih _ (by omega)

theorem parity_overlap (hx : Repeats x (2*p)) (hy : Repeats y (2*q)) (he : Matches x y n)
    (hn : 2*p+2*q≤n+3) (hl : 2≤p) (hk : 0<q)
    (hu : ∀ i, x i≤1) (hg : win x 0 (2*p)%2=p%2) (hh : win y 0 (2*q)%2=q%2) :
    ∀ i, x i=y i :=
  common (inherit_period hx hy he hn hl hu hg hh) hy he (by omega) (by omega)

#print axioms all_starts
#print axioms inherit_period
#print axioms parity_overlap
end LangtonsAnt.Oblique.Clock.Pulse

/-!
# Returning headings and periodic tapes

The parity hypotheses in the overlap lemma are automatic for the
binary read word of a highway. At the block boundary the heading
returns, so the number of black reads has the parity of half the
period. No finiteness of the initial support is required here.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse

def bit (a : Bool) : Nat := if a then 1 else 0

def digit (s : State) (T : Nat) : Tape := fun i => bit (readColor s (T+i))

def code : Direction → Nat
  | .north => 0
  | .east => 1
  | .south => 2
  | .west => 3

variable {s t : State} {T P Q n i : Nat} {v w : Point}

theorem bit_inj {a b : Bool} (h : bit a=bit b) : a=b := by
  cases a <;> cases b <;> simp_all [bit]

theorem binary (s : State) (T i : Nat) : digit s T i≤1 := by
  unfold digit bit
  split <;> decide

theorem turn_cost (d : Direction) (c : Bool) :
    (code (turn c d)+2*bit c)%4=(code d+1)%4 := by
  cases d <;> cases c <;> decide

theorem heading (s : State) (T n : Nat) :
    (code (run s (T+n)).dir+2*win (digit s T) 0 n)%4=
      (code (run s T).dir+n)%4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : (code (run s (T+(n+1))).dir+2*digit s T n)%4=
        (code (run s (T+n)).dir+1)%4 :=
      turn_cost (run s (T+n)).dir (readColor s (T+n))
    rw [one,Nat.zero_add]
    omega

theorem price (h : HighwayFrom s T P v) :
    2*(P/2)=P ∧ win (digit s T) 0 P%2=P/2%2 := by
  have he := heading s T P
  rw [(h T (Nat.le_refl _)).2] at he
  omega

theorem periodic (h : HighwayFrom s T P v) : Repeats (digit s T) P := by
  intro i
  unfold digit
  rw [←Nat.add_assoc,h.reads_periodic (by omega)]

theorem half (h : HighwayFrom s T P v) :
    Repeats (digit s T) (2*(P/2)) ∧ win (digit s T) 0 (2*(P/2))%2=P/2%2 := by
  rw [(price h).1]
  exact ⟨periodic h,(price h).2⟩

theorem compare (he : Same s t n) (T : Nat) : Matches (digit s T) (digit t T) (n-T) := by
  intro i hi
  exact congrArg bit (he (T+i) (by omega))

theorem from_tail (he : Same s t n) (hn : T≤n)
    (ht : ∀ i, digit s T i=digit t T i) (i : Nat) : readColor s i=readColor t i := by
  by_cases hi : i<T
  · exact he i (by omega)
  · have h := ht (i-T)
    unfold digit at h
    rw [show T+(i-T)=i by omega] at h
    exact bit_inj h

#print axioms heading
#print axioms price
#print axioms half
#print axioms from_tail
end LangtonsAnt.Oblique.Clock.Pulse

/-!
# Overlap tests for physical observations

For a cap K, first round the largest possible period down to
an even number. Equal periods need all but one bit by parity. If the
periods differ their sum is at most twice this even cap minus
two. We assert equality of *reads*, not equality of the physical
displacements of two differently posed ants.
-/
namespace LangtonsAnt.Oblique.Clock.Pulse

variable {s t : State} {T P Q K n : Nat} {v w : Point}

theorem ordered (hq : 0<Q) (hlt : Q<P) (hh : HighwayFrom s T P v)
    (hg : HighwayFrom t T Q w) (hn : T+P+Q≤n+3) (he : Same s t n) :
    ∀ i, readColor s i=readColor t i := by
  have hp' := (price hh).1
  have hq' := (price hg).1
  exact from_tail he (by omega : T≤n)
    (parity_overlap (half hh).1 (half hg).1 (compare he T)
      (by omega) (by omega) (by omega) (binary s T) (half hh).2 (half hg).2)

theorem overlap (hp : 0<P) (hq : 0<Q) (hne : P≠Q)
    (hh : HighwayFrom s T P v) (hg : HighwayFrom t T Q w)
    (hn : T+P+Q≤n+3) (he : Same s t n) :
    ∀ i, readColor s i=readColor t i := by
  by_cases hlt : Q<P
  · exact ordered hq hlt hh hg hn he
  · exact fun i => (ordered hp (by omega) hg hh (by omega : T+Q+P≤n+3)
      (fun j hj => (he j hj).symm) i).symm

theorem equal (hp : 0<P) (hh : HighwayFrom s T P v) (hg : HighwayFrom t T P w)
    (hn : T+P≤n+1) (he : Same s t n) : ∀ i, readColor s i=readColor t i := by
  have hp' := (price hh).1
  have hc := compare he T
  have hsum (k : Nat) (hk : k<P) :
      win (digit s T) 0 k=win (digit t T) 0 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [one,one,ih (by omega),hc _ (by omega)]
  have hu (r : State) :
      win (digit r T) 0 P=win (digit r T) 0 (P-1)+digit r T (P-1) := by
    have hu := one (digit r T) 0 (P-1)
    rwa [show P-1+1=P by omega,Nat.zero_add] at hu
  have h₁ := (price hh).2
  have h₂ := (price hg).2
  rw [hu s,hsum (P-1) (by omega)] at h₁
  rw [hu t] at h₂
  have ha := binary s T (P-1)
  have hb := binary t T (P-1)
  have last : digit s T (P-1)=digit t T (P-1) := by omega
  apply from_tail he (by omega : T≤n)
  refine common (periodic hh) (periodic hg) ?_ (Nat.le_refl P) hp
  intro i hi
  by_cases hlt : i<n-T
  · exact hc i hlt
  · rwa [show i=P-1 by omega]

def width (K : Nat) := 2*(K/2)

def needed (T K : Nat) := if K≤1 then 0 else T+max (width K-1) (2*width K-5)

theorem width_iff : Within T K s ↔ Within T (width K) s := by
  unfold width
  constructor
  · rintro ⟨P,hp,hk,v,hh⟩
    have he := (price hh).1
    exact ⟨P,hp,by omega,v,hh⟩
  · rintro ⟨P,hp,hk,v,hh⟩
    exact ⟨P,hp,by omega,v,hh⟩

theorem bounded (hh : Within T K s) (hg : Within T K t)
    (hn : needed T K≤n) (he : Same s t n) : ∀ i, readColor s i=readColor t i := by
  obtain ⟨P,hp,ha,v,hv⟩ := hh
  obtain ⟨Q,hq,hb,w,hw⟩ := hg
  have hp' := (price hv).1
  have hq' := (price hw).1
  unfold needed width at hn
  rw [ite_eq_right (by omega)] at hn
  by_cases heq : P=Q
  · subst Q
    exact equal hp hv hw (by omega) he
  · exact overlap hp hq heq hv hw (by omega) he

theorem no_small (hk : K≤1) : ¬Within T K s := by
  rintro ⟨P,hp,ha,v,hv⟩
  have := (price hv).1
  omega

#print axioms equal
#print axioms ordered
#print axioms overlap
#print axioms width_iff
#print axioms bounded
#print axioms no_small
end LangtonsAnt.Oblique.Clock.Pulse
