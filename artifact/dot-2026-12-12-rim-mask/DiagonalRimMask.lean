import BoardTraceDistance

/-!
# Lossless omission of both rims at a fresh eastern cut

When the head lies west of a fresh cut both before and after a strip walk,
the signed checker sums on suffix columns and all rows through their lower
ends vanish modulo four.  Each such row determines one lower endpoint
from strictly later columns, then its column determines the upper endpoint.
The decoder runs from east to west and needs only interior heights.
-/

namespace LangtonsAnt.RimMask
open BoardTrace

/-- Only *this* row/column's writes need to belong to the given list. -/
theorem stripe_local_run (b : Bool) (X : Int) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : ∀ i, i < n → coord b (run s i).pos = X → (run s i).pos ∈ xs) :
    (ray b X (run s n) - ray b X s + stripe b X s.board (run s n).board xs) % 4 = 0 := by
  induction n with
  | zero =>
    have hz : stripe b X s.board s.board xs = 0 := by
      clear hd hc
      induction xs with
      | nil => rfl
      | cons p xs ih =>
        change dye b X s.board s.board p + stripe b X s.board s.board xs = 0
        simp [ih,dye,change]
    rw [run_zero,hz]
    omega
  | succ n ih =>
    have hi := ih (fun i hi => hc i (by omega))
    have hr := ray_step b X (run s n)
    rw [run_succ,show (step (run s n)).board =
      flip (run s n).board (run s n).pos by rfl]
    by_cases hp : (run s n).pos ∈ xs
    · rw [stripe_flip b X _ _ _ hd hp]
      omega
    · have hn : coord b (run s n).pos ≠ X := fun h => hp (hc n (by omega) h)
      rw [stripe_unaffected b X _ _ hp]
      simp only [delta,hn,↓reduceIte,Int.mul_zero] at hr
      omega

def line (b : Bool) (X B : Int) (j : Nat) : Point :=
  if b then (B+j-X,X) else (X,B+j-X)

theorem line_nodup (b : Bool) (X B : Int) (n : Nat) :
    ((List.range n).map (line b X B)).Nodup := by
  suffices h : ∀ il : List Nat, il.Nodup → (il.map (line b X B)).Nodup from
    h _ List.nodup_range
  intro il hd
  induction il with
  | nil => simp
  | cons i il ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hd.2⟩
    rintro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have he' : j=i := by cases b <;> simp [line] at he <;> omega
    exact hd.1 (he' ▸ hj)

theorem line_mem {b : Bool} {X B : Int} {p : Point} {W : Nat}
    (hx : coord b p = X) (hw : B ≤ weight p ∧ weight p ≤ B+W) :
    p ∈ (List.range (W+1)).map (line b X B) := by
  refine List.mem_map.mpr ⟨(weight p-B).toNat,List.mem_range.mpr (by omega),?_⟩
  obtain ⟨x,y⟩ := p
  cases b <;> simp [line,weight,coord] at hx hw ⊢ <;> omega

def charge (j : Nat) (c : Bool) : Int :=
  if c then if j%2=0 then 1 else -1 else 0

def alt (n : Nat) (f : Nat → Bool) : Int :=
  ((List.range n).map (fun i => charge i (f i))).sum

theorem stripe_line {b : Bool} {X B : Int} {a c : Board} {n : Nat}
    (h : ∀ i : Nat, i < n → a (line b X B i) = false) :
    stripe b X a c ((List.range n).map (line b X B)) =
      if B%2=0 then alt n (fun i => c (line b X B i))
      else -alt n (fun i => c (line b X B i)) := by
  induction n with
  | zero => simp [stripe,alt]
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    have he : dye b X a c (line b X B n) =
        if B%2=0 then charge n (c (line b X B n)) else -charge n (c (line b X B n)) := by
      have hx : coord b (line b X B n) = X := by cases b <;> rfl
      have hw : (line b X B n).1 + (line b X B n).2 = B+n := by
        cases b <;> simp [line] <;> omega
      simp only [dye,change,checkerSign,hx,delta,hw,h n (by omega)]
      cases c (line b X B n) <;> simp [charge] <;>
        (repeat' first | omega | split)
    simp only [stripe,alt,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Int.add_zero] at ih ⊢
    rw [he,ih]
    split <;> omega

theorem alt_line_zero {b : Bool} {X B : Int} {s : State} {n W : Nat}
    (hb : ∀ i : Nat, i ≤ W → s.board (line b X B i) = false)
    (hp : ∀ i, i < n → coord b (run s i).pos = X →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (hc : (coord b (middle s) < 2*X ∧ coord b (middle (run s n)) < 2*X) ∨
      (2*X < coord b (middle s) ∧ 2*X < coord b (middle (run s n)))) :
    alt (W+1) (fun i => (run s n).board (line b X B i)) % 4 = 0 := by
  have h := stripe_local_run b X s n (line_nodup b X B (W+1))
    (fun i hi hx => line_mem hx (hp i hi hx))
  rw [stripe_line (fun i hi => hb i (by omega))] at h
  have h₀ := ray_fold b X s
  have h₁ := ray_fold b X (run s n)
  unfold fold4 clip remainder at h₀ h₁
  split at h <;> omega

abbrev Mask := Nat → Nat → Bool

/-- Suffix bits in (column offset, relative height) order. -/
def suffix (X B : Int) (b : Board) : Mask :=
  fun x h => b (X+x,B+h-(X+x))

def Rims (W : Nat) (m : Mask) : Prop :=
  ∀ x, alt (W+1) (m x) % 4 = 0 ∧ alt (W+1) (fun h => m (x+h) h) % 4 = 0

/-- Any initially white suffix, revisited arbitrarily often during the
segment.  The ant need not stay on its east side, or move periodically.
The midpoint conditions hold for strict western endpoints, and also
allow starting at an east launch strictly above the bottom rim. -/
theorem fresh_rims {X B : Int} {W n : Nat} {s : State}
    (h₀ : (middle s).1 < 2*X ∧ 2*(B-X) < (middle s).2)
    (h₁ : (middle (run s n)).1 < 2*X ∧ 2*(B-X) < (middle (run s n)).2)
    (hb : ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+W → s.board p = false)
    (hp : ∀ i, i < n → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W) :
    Rims W (suffix X B (run s n).board) := by
  intro x
  constructor
  · refine alt_line_zero (b:=false) (X:=X+x) (B:=B) ?_ (fun i hi _ => hp i hi) (.inl ?_)
    · intro i hi
      apply hb <;> simp [line,weight] <;> omega
    · simp [coord]; omega
  · have he : (fun h => suffix X B (run s n).board (x+h) h) =
        (fun i => (run s n).board (line true (B-(X+x)) B i)) := by
      funext i
      simp only [suffix,line,↓reduceIte]
      congr 1
      apply Prod.ext <;> simp <;> omega
    rw [he]
    refine alt_line_zero ?_ (fun i hi _ => hp i hi) (.inr ?_)
    · intro i hi
      apply hb <;> simp [line,weight] <;> omega
    · simp [coord]; omega

private theorem alt_succ (n : Nat) (f : Nat → Bool) :
    alt (n+1) f = alt n f + charge n (f n) := by
  simp [alt,List.range_succ]

private theorem alt_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ j, j < n → f j = g j) : alt n f = alt n g := by
  unfold alt
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [h j (List.mem_range.mp hj)]

private theorem erase_charge (i n : Nat) (f : Nat → Bool) :
    alt n (fun j => if j=i then false else f j) =
      alt n f - (if i < n then charge i (f i) else 0) := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    rw [alt_succ,alt_succ,ih]
    by_cases he : n=i
    · subst n; simp [show charge i false = 0 by simp [charge]]
    · simp only [he,↓reduceIte]
      split <;> split <;> omega

/-- Reconstruct a single omitted entry; computing modulo four also
allows checking the complete signed sum separately. -/
def recover (n i : Nat) (f : Nat → Bool) : Bool :=
  decide (alt n (fun j => if j=i then false else f j) % 4 ≠ 0)

theorem recover_exact {n i : Nat} {f g : Nat → Bool}
    (hi : i < n) (hf : alt n f % 4 = 0)
    (hg : ∀ j, j < n → j ≠ i → g j = f j) :
    recover n i g = f i := by
  have he : alt n (fun j => if j=i then false else g j) =
      alt n (fun j => if j=i then false else f j) := by
    apply alt_congr
    intro j hj
    split
    · rfl
    · exact hg j hj (by assumption)
  unfold recover
  rw [he,erase_charge,ite_eq_left hi]
  cases hc : f i <;> by_cases hp : i%2=0 <;> simp [hp,charge] <;> omega

def column (W : Nat) (f : Nat → Bool) (tail : Mask) : Nat → Bool :=
  let lo := recover (W+1) 0 (fun h => tail (h-1) h)
  let body := fun h => if h=0 then lo else f h
  let hi := recover (W+1) W body
  fun h => if h=W then hi else body h

def restore (W : Nat) : Nat → Mask → Mask
  | 0, _ => fun _ _ => false
  | n+1, f =>
    let tail := restore W n (fun x => f (x+1))
    let first := column W (f 0) tail
    fun x => if x=0 then first else tail (x-1)

/-- Finite length counts columns, not cells.  The decoder never consults
f at heights 0,W or at x≥n.  Both omitted bits are unique. -/
theorem restore_exact {W n : Nat} {f m : Mask} (hr : Rims W m)
    (hl : ∀ x, n ≤ x → ∀ h, h ≤ W → m x h = false)
    (hf : ∀ x, x < n → ∀ h, 0 < h → h < W → f x h = m x h) :
    ∀ x h, h ≤ W → restore W n f x h = m x h := by
  induction n generalizing f m with
  | zero =>
    intro x h hh
    exact (hl x (by omega) h hh).symm
  | succ n ih =>
    let r : Mask := fun x => m (x+1)
    let d : Mask := fun x => f (x+1)
    have hr' : Rims W r := by
      intro x
      obtain ⟨h₁,h₂⟩ := hr (x+1)
      refine ⟨h₁,?_⟩
      simpa only [r,show ∀ h : Nat, x+h+1=x+1+h by intro h; omega] using h₂
    have ht := ih (m:=r) (f:=d) hr' (fun x hx => hl (x+1) (by omega))
      (fun x hx => hf (x+1) (by omega))
    intro x h hh
    cases x with
    | succ x =>
      simpa [restore,d,r] using ht x h hh
    | zero =>
      let tail := restore W n d
      let low := recover (W+1) 0 (fun j => tail (j-1) j)
      let body := fun j => if j=0 then low else f 0 j
      have he : low = m 0 0 := by
        have hd : alt (W+1) (fun j => m j j) % 4 = 0 := by simpa using (hr 0).2
        apply recover_exact (by omega) hd
        intro j hj hn
        have hh' := ht (j-1) j (by omega)
        simpa [tail,r,show j-1+1=j by omega] using hh'
      have hu : recover (W+1) W body = m 0 W := by
        apply recover_exact (by omega) (hr 0).1
        intro j hj hn
        by_cases hz : j=0
        · simp [body,hz,he]
        · simp [body,hz,hf 0 (by omega) j (by omega) (by omega)]
      change (if h=W then recover (W+1) W body else body h) = m 0 h
      by_cases ht : h=W
      · simp [ht,hu]
      by_cases hz : h=0
      · simp [hz,body,he,show 0 ≠ W by omega]
      · simp [ht,hz,body,hf 0 (by omega) h (by omega) (by omega)]

private def bits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f n then 2^n + bits f n else bits f n

private theorem bits_lt (f : Nat → Bool) (n : Nat) : bits f n < 2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih => rw [bits,Nat.pow_succ]; split <;> omega

private theorem bits_at (f : Nat → Bool) {i n : Nat} (hi : i < n) :
    (bits f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits]
    by_cases he : i=n
    · subst i
      cases h : f n <;>
        simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (bits_lt f n)]
    · have hn : i<n := by omega
      split
      · rw [Nat.testBit_two_pow_add_gt hn,ih hn]
      · exact ih hn

/-- (W−1) bits per column. -/
def pack (W n : Nat) (m : Mask) : Nat :=
  bits (fun j => m (j/(W-1)) (j%(W-1)+1)) ((W-1)*n)

theorem pack_lt (W n : Nat) (m : Mask) : pack W n m < 2^((W-1)*n) :=
  bits_lt _ _

def unpack (W n z : Nat) : Mask :=
  restore W n (fun x h => z.testBit ((W-1)*x+(h-1)))

theorem unpack_pack {W n : Nat} {m : Mask} (hr : Rims W m)
    (hl : ∀ x, n ≤ x → ∀ h, h ≤ W → m x h = false) :
    ∀ x h, h ≤ W → unpack W n (pack W n m) x h = m x h := by
  refine restore_exact hr hl ?_
  intro x hx h hh hu
  have hk : (W-1)*x+(h-1) < (W-1)*n := by
    have hm := Nat.mul_le_mul_left (W-1) hx
    rw [Nat.mul_succ] at hm
    omega
  have hp : 0 < W-1 := by omega
  have hj : h-1 < W-1 := by omega
  unfold pack
  rw [bits_at _ hk,Nat.mul_add_div hp,Nat.mul_add_mod,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero,Nat.sub_add_cancel hh]

private theorem far_blank {s : State} {n : Nat} {p : Point} (hb : s.board p = false)
    (hp : ∀ i, i < n → (run s i).pos.1 < p.1) : (run s n).board p = false := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    have he : p ≠ (run s n).pos := by
      intro he
      have h := hp n (by omega)
      rw [he] at h
      omega
    change flip (run s n).board (run s n).pos p = false
    rw [flip_other _ he]
    exact ih (fun i hi => hp i (by omega))

/-- From an east launch on the cut to a western state, the potentially
nonblank part of the east suffix fits into (W−1)·L bits, not (W+1)·L.
No restriction on how many times the cut was crossed in between. -/
theorem fresh_suffix_pack {X B : Int} {W n L : Nat} {s : State}
    (hx : s.pos.1 = X) (he : s.dir = .east) (hy : B < weight s.pos)
    (hx' : (run s n).pos.1 < X) (hy' : B ≤ weight (run s n).pos)
    (hb : ∀ p : Point, X ≤ p.1 → B ≤ weight p → weight p ≤ B+W → s.board p = false)
    (hp : ∀ i, i < n → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+W)
    (hl : ∀ i, i < n → (run s i).pos.1 < X+L) :
    ∃ z : Nat, z < 2^((W-1)*L) ∧ ∀ x h, h ≤ W →
      unpack W L z x h = (run s n).board (X+x,B+h-(X+x)) := by
  have h₀ : (middle s).1 < 2*X ∧ 2*(B-X) < (middle s).2 := by
    simp [middle,he,move]; unfold weight at hy; omega
  have h₁ : (middle (run s n)).1 < 2*X ∧ 2*(B-X) < (middle (run s n)).2 := by
    unfold weight at hy'
    cases hd : (run s n).dir <;> simp [middle,hd,move] <;> omega
  have hr := fresh_rims h₀ h₁ hb hp
  refine ⟨_,pack_lt W L (suffix X B (run s n).board),unpack_pack hr ?_⟩
  intro x hx h hh
  apply far_blank
  · apply hb <;> simp [weight] <;> omega
  · intro i hi
    have := hl i hi
    simp
    omega

#print axioms stripe_local_run
#print axioms fresh_rims
#print axioms restore_exact
#print axioms pack_lt
#print axioms unpack_pack
#print axioms fresh_suffix_pack
end LangtonsAnt.RimMask
