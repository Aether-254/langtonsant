import LangtonsAnt

/-!
# Exposed-column capacity and the exact boundary moment

A path starts and ends strictly west of X and does not advance beyond X.
Only the visits to X are height-constrained. Each visit pair in that
column exchanges an occupied and an unoccupied checkerboard slot in
one direction. A weighted balance therefore recovers the exact number
of completed returns from the two endpoint boards. In a fresh column
of aligned span 2m the capacity is m(m+1)/2.
-/

namespace LangtonsAnt.ExposedColumn

def site (X B : Int) (i : Nat) : Point := (X,B+i-X)

def signed (f : Nat → Int) (i : Nat) : Int :=
  if i%2=0 then f i else -f i

def entry (X B : Int) (a : Board) (f : Nat → Int) (i : Nat) : Int :=
  if a (site X B i) then signed f i else 0

def sum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sum g n + g n

def value (X B : Int) (m : Nat) (a : Board) (f : Nat → Int) : Int :=
  sum (entry X B a f) (2*m+1)

/-- The signed first moment with centre at height B+m. -/
def moment (X B : Int) (m : Nat) (a : Board) : Int :=
  value X B m a (fun i => (i:Int)-m)

def mass (X B : Int) (m : Nat) (a : Board) : Int :=
  value X B m a (fun _ => 1)

def prefixMass (X B : Int) (a : Board) (k : Nat) : Int :=
  sum (entry X B a (fun _ => 1)) k

def Exposed (s : State) (X B : Int) (m n : Nat) : Prop :=
  ∀ i, i ≤ n → (run s i).pos.1 ≤ X ∧ ((run s i).pos.1 = X →
    B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+2*m)

def Fresh (X B : Int) (m : Nat) (a : Board) : Prop :=
  ∀ i : Nat, i ≤ 2*m → a (site X B i) = false

/-- Number of returns to X−1 from X in n steps. -/
def returns (X : Int) (s : State) : Nat → Nat
  | 0 => 0
  | n+1 => (if s.pos.1=X ∧ (step s).pos.1<X then 1 else 0) + returns X (step s) n

private theorem site_inj {X B : Int} {i j : Nat} (h : site X B i = site X B j) : i=j := by
  simp only [site,Prod.mk.injEq] at h
  omega

private theorem sum_flip (X B : Int) (a : Board) (f : Nat → Int) (i n : Nat) :
    sum (entry X B (flip a (site X B i)) f) n - sum (entry X B a f) n =
      if i<n then (if a (site X B i) then -signed f i else signed f i) else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,sum]
    by_cases he : n=i
    · subst n
      simp only [Nat.lt_irrefl,↓reduceIte,Nat.lt_succ_self] at ih ⊢
      have he : entry X B (flip a (site X B i)) f i - entry X B a f i =
          if a (site X B i) then -signed f i else signed f i := by
        cases h : a (site X B i) <;> simp [entry,h]
      omega
    have he' : entry X B (flip a (site X B i)) f n = entry X B a f n := by
      rw [entry,entry,flip_other _ (show site X B n ≠ site X B i from fun h => he (site_inj h))]
    rw [he']
    split at ih <;> split <;> omega

private theorem west_value {X B : Int} {s : State} (m : Nat) (f : Nat → Int)
    (hw : s.pos.1<X) : value X B m (step s).board f = value X B m s.board f := by
  have he : entry X B (step s).board f = entry X B s.board f := by
    funext i
    have hn : site X B i ≠ s.pos := by intro h; have := congrArg Prod.fst h;unfold site at this;omega
    simp only [entry,show (step s).board=flip s.board s.pos from rfl,flip_other _ hn]
  rw [value,value,he]

private theorem delta {X B : Int} {m : Nat} {s : State}
    (f : Nat → Int) (hx : s.pos.1=X) (h : B ≤ weight s.pos ∧ weight s.pos ≤ B+2*m) :
    value X B m (step s).board f - value X B m s.board f =
      if s.board s.pos then -signed f (weight s.pos-B).toNat else signed f (weight s.pos-B).toNat := by
  let i := (weight s.pos-B).toNat
  have hi : i<2*m+1 := by dsimp [i];omega
  have hp : site X B i = s.pos := by
    refine Prod.ext hx.symm ?_
    simp only [site,i,weight] at *
    omega
  have hf := sum_flip X B s.board f i (2*m+1)
  rw [hp,ite_eq_left hi] at hf
  exact hf

private theorem reflect {X B : Int} {s : State} {m : Nat}
    (ha : (B+1)%2=axisParity s) (hx : s.pos.1=X) (hd : s.dir=.east)
    (hb : B ≤ weight s.pos ∧ weight s.pos ≤ B+2*m)
    (hb' : B ≤ weight (step s).pos ∧ weight (step s).pos ≤ B+2*m)
    (he : (step (step s)).pos.1 ≤ X) :
    (step (step s)).pos.1 < X ∧ ∃ i : Nat, i < 2*m ∧
      ∀ f : Nat → Int, value X B m (step (step s)).board f - value X B m s.board f =
        f (i+1) - f i := by
  let j := (weight s.pos-B).toNat
  let k := (weight (step s).pos-B).toNat
  have hpar : j%2=0 := by
    simp only [axisParity,hd,Direction.horizontal,↓reduceIte] at ha
    dsimp [j]
    omega
  have hdir : (step s).dir = turn (s.board s.pos) s.dir := rfl
  have hx' : (step s).pos.1=X := by
    cases h : s.board s.pos <;> simp [step,h,hd,turn,move,Direction.right,Direction.left,hx]
  have hpos : (step s).pos = move s.pos (step s).dir := rfl
  have hpos' : (step (step s)).pos = move (step s).pos
      (turn ((step s).board (step s).pos) (step s).dir) := rfl
  rw [hpos'] at he
  cases h : s.board s.pos with
  | false =>
    have hds : (step s).dir = .south := by rw [hdir,h,hd];rfl
    have hw : weight (step s).pos=weight s.pos-1 := by
      rw [hpos,hds]
      simp only [weight,move]
      omega
    have h' : (step s).board (step s).pos=false := by
      cases hb : (step s).board (step s).pos <;>
        simp [hb,hds,hx',turn,move,Direction.left] at he ⊢ <;> omega
    have hj : j=k+1 := by dsimp [j,k];omega
    have hk : k%2≠0 := by omega
    refine ⟨by rw [hpos',h',hds];simp [turn,move,Direction.right,hx'];omega,k,
      by dsimp [j,k] at *;omega,?_⟩
    intro f
    have ha₁ := delta (m:=m) f hx hb
    have ha₂ := delta (m:=m) f hx' hb'
    change value X B m (step s).board f - value X B m s.board f =
      if s.board s.pos then -signed f j else signed f j at ha₁
    change value X B m (step (step s)).board f - value X B m (step s).board f =
      if (step s).board (step s).pos then -signed f k else signed f k at ha₂
    simp [signed,h,h',hpar,hk] at ha₁ ha₂
    rw [hj] at ha₁
    omega
  | true =>
    have hds : (step s).dir = .north := by rw [hdir,h,hd];rfl
    have hw : weight (step s).pos=weight s.pos+1 := by
      rw [hpos,hds]
      simp only [weight,move]
      omega
    have h' : (step s).board (step s).pos=true := by
      cases hb : (step s).board (step s).pos <;>
        simp [hb,hds,hx',turn,move,Direction.right] at he ⊢ <;> omega
    have hj : k=j+1 := by dsimp [j,k];omega
    have hk : k%2≠0 := by omega
    refine ⟨by rw [hpos',h',hds];simp [turn,move,Direction.left,hx'];omega,j,
      by dsimp [j,k] at *;omega,?_⟩
    intro f
    have ha₁ := delta (m:=m) f hx hb
    have ha₂ := delta (m:=m) f hx' hb'
    change value X B m (step s).board f - value X B m s.board f =
      if s.board s.pos then -signed f j else signed f j at ha₁
    change value X B m (step (step s)).board f - value X B m (step s).board f =
      if (step s).board (step s).pos then -signed f k else signed f k at ha₂
    simp [signed,h,h',hpar,hk] at ha₁ ha₂
    rw [hj] at ha₂
    omega

private theorem tail {X B : Int} {m n k : Nat} {s : State}
    (h : Exposed s X B m (n+k)) : Exposed (run s n) X B m k := by
  intro i hi
  rw [←run_add]
  exact h _ (by omega)

/-- One adjacent exchange for every completed return; the edge list
works simultaneously for every choice of the weight function. -/
theorem exchanges {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) :
    ∃ L : List Nat, L.length=returns X s n ∧ (∀ i ∈ L, i<2*m) ∧
      ∀ f : Nat → Int, value X B m (run s n).board f - value X B m s.board f =
        (L.map (fun i => f (i+1)-f i)).sum := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[],rfl,by simp,by simp⟩
    | succ n =>
      have h₁ : (step s).pos.1 ≤ X ∧ ((step s).pos.1=X →
          B≤weight (step s).pos ∧ weight (step s).pos≤B+2*m) := hex 1 (by omega)
      have hs : s.pos.1 ≠ X := by omega
      by_cases hw' : (step s).pos.1 < X
      · rw [show n+1=1+n by omega,run_add] at hend ⊢
        rw [show 1+n=n+1 by omega,returns,ite_eq_right (by omega),Nat.zero_add]
        rw [show n+1=1+n by omega] at hex
        obtain ⟨L,hl,he,hg⟩ := ih n (by omega) (ha.trans (axisParity_step _).symm)
          hw' (tail hex) hend
        refine ⟨L,hl,he,fun f => ?_⟩
        rw [←hg,west_value m f hw]
        rfl
      have h₁x : (step s).pos.1=X := by omega
      have hd : (step s).dir=.east := by
        have hp : (step s).pos = move s.pos (step s).dir := rfl
        rw [hp] at h₁x
        cases h : (step s).dir <;> rw [h] at h₁x <;> simp only [move] at h₁x <;> first | rfl | omega
      have h₂x : (step (step s)).pos.1=X := by
        change (move _ (turn _ (step s).dir)).1 = _
        rw [hd]
        cases h : (step s).board (step s).pos <;> simp [turn,Direction.left,Direction.right,move,h₁x]
      have hlen : 2 ≤ n := by
        cases n with
        | zero => change (step s).pos.1 < X at hend;omega
        | succ n =>
          cases n with
          | zero => change (step (step s)).pos.1 < X at hend;omega
          | succ n => omega
      obtain ⟨h₃x,i,hi,hf⟩ := reflect (m:=m) (ha.trans (axisParity_step _).symm)
        h₁x hd (h₁.2 h₁x) ((hex 2 (by omega)).2 h₂x) (hex 3 (by omega)).1
      obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
      have hsum : k+2+1=3+k := by omega
      rw [hsum,run_add] at hend ⊢
      rw [hsum] at hex
      obtain ⟨L,hl,he,hg⟩ := ih k (by omega) (ha.trans (axisParity_run s 3).symm)
        h₃x (tail hex) hend
      refine ⟨i::L,?_,by rw [List.forall_mem_cons];exact ⟨hi,he⟩,fun f => ?_⟩
      · rw [←hsum,returns,returns,returns,List.length_cons,hl]
        simp only [hs,h₁x,h₂x,h₃x,↓reduceIte,and_self,
          Int.lt_irrefl,and_false,Nat.zero_add]
        rw [Nat.add_comm]
        rfl
      · rw [List.map_cons,List.sum_cons,←hg,←hf]
        change value X B m (run (run s 3) k).board f - value X B m s.board f =
          value X B m (run s 3).board f - value X B m (step s).board f +
          (value X B m (run (run s 3) k).board f - value X B m (run s 3).board f)
        rw [west_value m f hw]
        omega

private theorem fresh_zero {X B : Int} {m : Nat} {a : Board}
    (hf : Fresh X B m a) (f : Nat → Int) (k : Nat) (hk : k ≤ 2*m+1) :
    sum (entry X B a f) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum,ih (by omega),entry,hf k (by omega)];rfl

/-- The count is determined by the endpoint column alone when it starts
white, and by the difference of endpoint moments on arbitrary boards. -/
theorem moment_exact {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) :
    moment X B m (run s n).board - moment X B m s.board = returns X s n := by
  obtain ⟨L,hl,hmem,hf⟩ := exchanges ha hw hex hend
  clear hmem
  unfold moment
  rw [hf,←hl]
  clear hl hf
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons];omega

theorem mass_exact {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) :
    mass X B m (run s n).board = mass X B m s.board := by
  obtain ⟨L,hl,hmem,hf⟩ := exchanges ha hw hex hend
  clear hmem
  apply Int.sub_eq_zero.mp
  unfold mass
  rw [hf]
  clear hf hl
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons,List.sum_cons,ih];rfl

private theorem cut_weight (X B : Int) (a : Board) (k n : Nat) :
    sum (entry X B a (fun i => if i<k then 1 else 0)) n = prefixMass X B a (min n k) := by
  induction n with
  | zero => simp [sum,prefixMass]
  | succ n ih =>
    rw [sum,ih]
    by_cases h : n<k
    · rw [Nat.min_eq_left (by omega : n ≤ k),Nat.min_eq_left (by omega : n+1 ≤ k)]
      simp only [prefixMass,sum,entry,signed,h,↓reduceIte]
    · rw [Nat.min_eq_right (by omega : k ≤ n),Nat.min_eq_right (by omega : k ≤ n+1)]
      simp [entry,signed,h]

theorem prefix_antitone {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X)
    (k : Nat) (hk : k ≤ 2*m+1) :
    prefixMass X B (run s n).board k ≤ prefixMass X B s.board k := by
  obtain ⟨L,hl,hmem,hf⟩ := exchanges ha hw hex hend
  clear hmem
  have h := hf (fun i => if i<k then 1 else 0)
  simp only [value,cut_weight,Nat.min_eq_right hk] at h
  suffices hzero : (L.map (fun i => (if i+1<k then (1:Int) else 0) -
      (if i<k then 1 else 0))).sum ≤ 0 by omega
  clear h hf hl
  induction L with
  | nil => exact Int.le_refl _
  | cons a L ih => rw [List.map_cons,List.sum_cons];split <;> split <;> omega

/-- Ballot condition: starting white, every initial segment of the
column has at least as many black odd levels as black even levels, with
equality on the entire column. -/
def Ballot (X B : Int) (m : Nat) (a : Board) : Prop :=
  mass X B m a = 0 ∧ ∀ k, k ≤ 2*m+1 → prefixMass X B a k ≤ 0

theorem ballot {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) (hf : Fresh X B m s.board) :
    Ballot X B m (run s n).board := by
  constructor
  · rw [mass_exact ha hw hex hend];exact fresh_zero hf _ _ (Nat.le_refl _)
  · intro k hk
    exact Int.le_trans (prefix_antitone ha hw hex hend k hk) (Int.le_of_eq (fresh_zero hf _ _ hk))

private theorem pair_bound (X B : Int) (a : Board) (m j : Nat) (h : j ≤ m) :
    let g := entry X B a (fun i => (i:Int)-m);
    -(j:Int) ≤ g (m-j)+g (m+j) ∧ g (m-j)+g (m+j) ≤ j := by
  dsimp only [entry,signed]
  split <;> split <;> (repeat' first | omega | split)

private theorem part_bound (X B : Int) (a : Board) (m j : Nat) (h : j ≤ m) :
    let g := entry X B a (fun i => (i:Int)-m)
    let delta := sum g (m+j+1) - sum g (m-j);
    -((j:Int)*(j+1)) ≤ 2*delta ∧ 2*delta ≤ (j:Int)*(j+1) := by
  let g := entry X B a (fun i => (i:Int)-m)
  induction j with
  | zero =>
    have hz : g m = 0 := by simp [g,entry,signed]
    change -((0:Int)*(0+1)) ≤ 2*(sum g (m+0+1)-sum g (m-0)) ∧
      2*(sum g (m+0+1)-sum g (m-0)) ≤ (0:Int)*(0+1)
    simp [sum,hz]
  | succ j ih =>
    have ih' := ih (by omega)
    have hp : -((j+1:Nat):Int) ≤ g (m-(j+1))+g (m+(j+1)) ∧
        g (m-(j+1))+g (m+(j+1)) ≤ (j+1:Nat) := pair_bound X B a m (j+1) h
    have hrec : sum g (m+(j+1)+1)-sum g (m-(j+1)) =
        sum g (m+j+1)-sum g (m-j) + (g (m-(j+1))+g (m+(j+1))) := by
      rw [show m-j=m-(j+1)+1 by omega,sum.eq_2 g (m-(j+1)),sum.eq_2 g (m+(j+1)),←Nat.add_assoc m j 1]
      omega
    have hmul : ((j+1:Nat):Int)*(((j+1:Nat):Int)+1) =
        (j:Int)*(j+1)+2*((j+1:Nat):Int) := by
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add (j:Int),Int.mul_one]
      omega
    change -((j:Int)*(j+1)) ≤ 2*(sum g (m+j+1)-sum g (m-j)) ∧
      2*(sum g (m+j+1)-sum g (m-j)) ≤ (j:Int)*(j+1) at ih'
    change -(((j+1:Nat):Int)*(((j+1:Nat):Int)+1)) ≤ 2*(sum g (m+(j+1)+1)-sum g (m-(j+1))) ∧
      2*(sum g (m+(j+1)+1)-sum g (m-(j+1))) ≤ ((j+1:Nat):Int)*(((j+1:Nat):Int)+1)
    rw [hrec,hmul]
    omega

theorem moment_bound (X B : Int) (m : Nat) (a : Board) :
    -((m:Int)*(m+1)) ≤ 2*moment X B m a ∧ 2*moment X B m a ≤ (m:Int)*(m+1) := by
  have h := part_bound X B a m m (Nat.le_refl _)
  simp only [Nat.sub_self,sum,Int.sub_zero,show m+m=2*m by omega] at h
  exact h

/-- A fresh column has capacity at most m(m+1)/2. For a non-white
initial column the exact residual capacity is given by its moment. -/
theorem residual_capacity {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) :
    2*((returns X s n:Int) + moment X B m s.board) ≤ (m:Int)*(m+1) := by
  have := moment_exact ha hw hex hend
  have := (moment_bound X B m (run s n).board).2
  omega

theorem capacity {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) (hf : Fresh X B m s.board) :
    2*returns X s n ≤ m*(m+1) := by
  have hz : moment X B m s.board=0 := fresh_zero hf _ _ (Nat.le_refl _)
  have h := residual_capacity ha hw hex hend
  rw [hz,Int.add_zero,show ((m:Int)*(m+1))=((m*(m+1):Nat):Int) by simp] at h
  omega

theorem capacity_arbitrary {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hend : (run s n).pos.1<X) :
    returns X s n ≤ m*(m+1) := by
  have hr := residual_capacity ha hw hex hend
  have hl := (moment_bound X B m s.board).1
  rw [show ((m:Int)*(m+1))=((m*(m+1):Nat):Int) by simp] at hr hl
  omega

theorem returns_succ (X : Int) (s : State) (n : Nat) :
    returns X s (n+1) = returns X s n +
      if (run s n).pos.1=X ∧ (run s (n+1)).pos.1<X then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [returns]
  | succ n ih =>
    rw [returns,returns.eq_2 X s n,ih]
    have he (k : Nat) : run (step s) k = run s (k+1) := by
      rw [show k+1=1+k by omega,run_add];rfl
    rw [he,he,←Nat.add_assoc]

/-- An incomplete terminal visit contributes no return. -/
theorem completed_prefix {X : Int} {s : State} (hw : s.pos.1<X) (n : Nat) :
    ∃ k, k≤n ∧ (run s k).pos.1<X ∧ returns X s n = returns X s k := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,hw,rfl⟩
  | succ n ih =>
    by_cases h : (run s (n+1)).pos.1<X
    · exact ⟨n+1,Nat.le_refl _,h,rfl⟩
    obtain ⟨k,hk,hx,hret⟩ := ih
    exact ⟨k,by omega,hx,by rw [returns_succ,ite_eq_right (by omega),Nat.add_zero,hret]⟩

theorem fresh_capacity {X B : Int} {s : State} {m n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B m n) (hf : Fresh X B m s.board) :
    2*returns X s n ≤ m*(m+1) := by
  obtain ⟨k,hk,hx,hret⟩ := completed_prefix hw n
  rw [hret]
  exact capacity ha hw (fun i hi => hex i (by omega)) hx hf

theorem span_fourteen {X B : Int} {s : State} {n : Nat}
    (ha : (B+1)%2=axisParity s) (hw : s.pos.1<X)
    (hex : Exposed s X B 7 n) (hf : Fresh X B 7 s.board) :
    returns X s n ≤ 28 := by
  have := fresh_capacity ha hw hex hf
  omega

#print axioms exchanges
#print axioms moment_exact
#print axioms mass_exact
#print axioms prefix_antitone
#print axioms ballot
#print axioms moment_bound
#print axioms residual_capacity
#print axioms capacity_arbitrary
#print axioms fresh_capacity
#print axioms span_fourteen

end LangtonsAnt.ExposedColumn

