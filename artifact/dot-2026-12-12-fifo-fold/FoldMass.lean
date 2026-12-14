import FoldStart

/-!
# Exact east mass in a block of m columns

The tape permutes one period's headings. Its horizontal arrivals
number P/2 and the excess of east over west is m. Consequently its
east-arrival count E satisfies 4E = P + 2m.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def headings (s : State) (X R : Int) (n : Nat) : List Direction :=
  (tape s X R n).map (fun t => (run s t).dir)

def east (d : Direction) := decide (d=.east)

def mass (s : State) (X R : Int) (n : Nat) : Nat :=
  ((headings s X R n).filter east).length

variable {s : State} {T P n e : Nat} {v : Point} {X Y R : Int}

private def report (s : State) (e n : Nat) : List Direction :=
  (List.range n).map (fun i => (run s (e+1+i)).dir)

private theorem report_net (s : State) (e n : Nat) :
    2*(((report s e n).filter east).length:Int)+(run s e).pos.1 =
      (((report s e n).filter Direction.horizontal).length:Int)+(run s (e+n)).pos.1 := by
  induction n with
  | zero => simp [report]
  | succ n ih =>
    have hu : report s e (n+1)=report s e n ++ [(run s (e+n+1)).dir] := by
      rw [report,report,List.range_succ,List.map_append,List.map_singleton]
      rw [show e+1+n=e+n+1 by omega]
    have hm : (run s (e+n+1)).pos=move (run s (e+n)).pos (run s (e+n+1)).dir := rfl
    rw [hu,show e+(n+1)=e+n+1 by omega,hm]
    cases hd : (run s (e+n+1)).dir <;>
      simp only [List.filter_append,List.length_append,Int.natCast_add] <;>
      simp [-run_succ,List.filter_cons,List.filter_nil,east,move,Direction.horizontal] at * <;> omega

private theorem horizontal_length (s : State) (X R : Int) (n : Nat) :
    ((headings s X R n).filter Direction.horizontal).length=(pairs s X R n).length := by
  rw [headings,tape,List.filter_map,List.length_map,List.filter_filter,pairs]
  congr 1
  apply List.filter_congr
  intro t _
  exact Bool.and_comm _ _

theorem Panel.east_mass (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    4*mass s X (X+v.1) (e+1+P)=P+2*v.1.toNat := by
  have he : T≤e := Nat.le_of_not_lt (fun ht =>
    Int.not_le_of_gt (h.far (e+1) (by omega)) hl.1.2)
  have hp : (headings s X (X+v.1) (e+1+P)).Perm (report s e P) :=
    h.tape_perm hl (fun t => (run s t).dir) (fun i hi => (h.shift i hi).2)
  have he₁ := (hp.filter east).length_eq
  have he₂ := (hp.filter Direction.horizontal).length_eq
  rw [horizontal_length] at he₂
  have hn := h.pair_count hl
  have hx := congrArg Prod.fst (h.shift e he).1
  change (run s (e+P)).pos.1=(run s e).pos.1+v.1 at hx
  have := report_net s e P
  have := h.advance
  unfold mass
  omega

private theorem arrivals (hw : s.pos.1<Y) (he : Y<(run s n).pos.1) :
    mass s Y (Y+1) n=eastCount s n Y := by
  let F (t : Nat) := decide ((run s t).dir=.east ∧ (run s t).pos.1=Y)
  have hf : mass s Y (Y+1) n=((List.range n).filter F).length := by
    rw [mass,headings,tape,List.filter_map,List.length_map,List.filter_filter]
    congr 1
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_def,east,F,inBlock,Bool.and_eq_true,decide_eq_true_eq]
    constructor <;> rintro ⟨hd,hx⟩ <;> exact ⟨hd,by omega⟩
  have h₀ : F 0=false := decide_eq_false (fun h => Int.ne_of_lt hw h.2)
  have h₁ : F n=false := decide_eq_false (fun h => Int.ne_of_gt he h.2)
  have ht : ((List.range (n+1)).filter F).length=((List.range n).filter F).length := by
    rw [List.range_succ,List.filter_append]
    simp only [List.filter_cons,h₁,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
  rw [hf,←ht,List.range_succ_eq_map,List.filter_cons,h₀,ite_eq_right (by decide : ¬false=true),
    List.filter_map,List.length_map,eastCount,east_is_times]
  rfl

private theorem submass (hle : X≤Y) :
    mass s X (Y+1) n=mass s X Y n+mass s Y (Y+1) n := by
  let F (t : Nat) := decide ((run s t).pos.1<Y)
  have hh := List.filter_append_perm F (tape s X (Y+1) n)
  have hleft : (tape s X (Y+1) n).filter F=tape s X Y n := by
    rw [tape,List.filter_filter,tape]
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [F,inBlock,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have hright : (tape s X (Y+1) n).filter (fun t => !F t)=tape s Y (Y+1) n := by
    rw [tape,List.filter_filter,tape]
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    simp only [F,inBlock,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  rw [hleft,hright] at hh
  have hv := ((hh.map (fun t => (run s t).dir)).filter east).length_eq
  rw [List.map_append,List.filter_append,List.length_append] at hv
  exact hv.symm

def ledger (s : State) (X : Int) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => ledger s X n k+eastCount s n (X+k)

theorem ledger_eq (hw : s.pos.1<X) {k : Nat} (he : X+k≤(run s n).pos.1) :
    ledger s X n k=mass s X (X+k) n := by
  induction k with
  | zero =>
    have hx : tape s X X n=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro j _ hh
      have hu := of_decide_eq_true hh
      omega
    rw [ledger,Int.natCast_zero,Int.add_zero,mass,headings,hx];rfl
  | succ k ih =>
    rw [ledger,Int.natCast_succ,←Int.add_assoc,submass (by omega),ih (by omega),
      arrivals (by omega) (by omega)]

theorem Panel.ledger_mass (h : Panel s T P v X) (hl : LastEastCrossing s X e) :
    4*ledger s X (e+1+P) v.1.toNat=P+2*v.1.toNat := by
  have hm := h.advance
  have hx := (h.terminal_pose hl).1
  rw [ledger_eq (s:=s) (n:=e+1+P) (k:=v.1.toNat) (X:=X) (h.far 0 (Nat.zero_le _)) (by omega),
    Int.toNat_of_nonneg (Int.le_of_lt hm),h.east_mass hl]

#print axioms Panel.east_mass
#print axioms Panel.ledger_mass

end LangtonsAnt.FreshPieces.Fold
