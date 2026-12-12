import PersistA.RealInterlacing

/-!
# An adjacent-support characterization of the northwest two-block boundary

The two blocks have different origins.  Starting at a local point in one
block, move by (-1, 1) and swap blocks at each step.  This *one* merged ray
contains the first block's even offsets and the other block's odd offsets.
Multiplicity here is physical visit multiplicity, not a support indicator.

On every such merged ray, the last occupied site must initially be white.
Between two consecutive occupied sites the initial colours differ precisely
when the forward site has odd multiplicity. These purely local conditions,
with arbitrary holes skipped, are also sufficient. Under within-block
legality they characterize consistency, without a test of any infinite tail.
-/

namespace LangtonsAnt.PersistA.MergedInterlacing

open SharedBoundary GateRebase

/-- A local physical coordinate with the block in which to read it.
`false` denotes U and `true` denotes V. -/
abbrev Site := Bool × Point

def forward (x : Site) : Site := (!x.1, Northwest.advance x.2 1)

def walk : Site → Nat → Site
  | x, 0 => x
  | x, n+1 => walk (forward x) n

theorem walk_even (x : Site) (n : Nat) :
    walk x (2 * n) = (x.1, Northwest.advance x.2 (2 * (n : Int))) := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.mul_succ, walk, walk, ih]
    simp only [forward, Bool.not_not, Northwest.advance_add]
    rw [show (1 : Int) + 1 + 2 * (n : Int) = 2 * ((n+1 : Nat) : Int) by omega]

theorem walk_odd (x : Site) (n : Nat) :
    walk x (2 * n + 1) = (!x.1, Northwest.advance x.2 (1 + 2 * (n : Int))) := by
  rw [walk, walk_even]
  simp only [forward, Northwest.advance_add]

def mult (B : Bool → Block) (x : Site) : Nat := (B x.1).N x.2

def entry (A : Bool → Board) (x : Site) : Bool := A x.1 x.2

/-- Number of visits strictly ahead. This quantity is for the proof only:
it does not occur in `LocalLaw`. -/
def mass (B : Bool → Block) (x : Site) : Nat :=
  Northwest.tailCount (B x.1) (Northwest.advance x.2 2) +
  Northwest.tailCount (B (!x.1)) (Northwest.advance x.2 1)

def Last (B : Bool → Block) (x : Site) : Prop :=
  ∀ j : Nat, mult B (walk x (j + 1)) = 0

/-- The next occupied site, ignoring all intermediate unvisited cells. -/
def Next (B : Bool → Block) (x y : Site) : Prop :=
  ∃ n : Nat, y = walk x (n + 1) ∧ 0 < mult B y ∧
    ∀ j : Nat, j < n → mult B (walk x (j + 1)) = 0

/-- Only support cells are tested. The colour at a hole is never read. -/
def LocalLaw (B : Bool → Block) (A : Bool → Board) : Prop :=
  ∀ x, 0 < mult B x →
    (Last B x → entry A x = false) ∧
    ∀ y, Next B x y → entry A x = (bit (mult B y) ^^ entry A y)

theorem mass_forward (B : Bool → Block) (x : Site) :
    mass B x = mult B (forward x) + mass B (forward x) := by
  have h := Northwest.tailCount_split (B (!x.1)) (Northwest.advance x.2 1)
  simp only [mass, mult, forward, Bool.not_not, Northwest.advance_add,
    show (1 : Int) + 1 = 2 by decide] at h ⊢
  omega

theorem mass_zero_of_last {B : Bool → Block} {x : Site} (h : Last B x) :
    mass B x = 0 := by
  have he : Northwest.tailCount (B x.1) (Northwest.advance x.2 2) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi hr
    obtain ⟨j,hj⟩ := (Northwest.onRay_iff _ _).mp hr
    have hz := h (2*j+1)
    rw [show 2*j+1+1 = 2*(j+1) by omega, walk_even] at hz
    simp only [mult] at hz
    have hs : (B x.1).Support (Northwest.advance x.2 (2 * ((j+1 : Nat) : Int))) := by
      refine ⟨i,List.mem_range.mp hi,?_⟩
      rw [hj, Northwest.advance_add]
      rw [show (2 : Int) + 2 * (j : Int) = 2 * ((j+1 : Nat) : Int) by omega]
    exact (Nat.ne_of_gt (((B x.1).support_iff _).mp hs)) hz
  have ho : Northwest.tailCount (B (!x.1)) (Northwest.advance x.2 1) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi hr
    obtain ⟨j,hj⟩ := (Northwest.onRay_iff _ _).mp hr
    have hz := h (2*j)
    rw [walk_odd] at hz
    simp only [mult] at hz
    have hs : (B (!x.1)).Support (Northwest.advance x.2 (1 + 2 * (j : Int))) := by
      refine ⟨i,List.mem_range.mp hi,?_⟩
      rw [hj, Northwest.advance_add]
    exact (Nat.ne_of_gt (((B (!x.1)).support_iff _).mp hs)) hz
  rw [mass, he, ho]

theorem last_or_next (B : Bool → Block) (x : Site) :
    Last B x ∨ ∃ y, Next B x y := by
  by_cases e : ∃ n : Nat, 0 < mult B (walk x (n+1))
  · right
    obtain ⟨n,hn⟩ := e
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases smaller : ∃ m : Nat, m < n ∧ 0 < mult B (walk x (m+1))
      · obtain ⟨m,hm,hm'⟩ := smaller
        exact ih m hm hm'
      · refine ⟨walk x (n+1),n,rfl,hn,?_⟩
        intro j hj
        exact Nat.eq_zero_of_not_pos (fun hp => smaller ⟨j,hj,hp⟩)
  · exact Or.inl (fun j => Nat.eq_zero_of_not_pos (fun hp => e ⟨j,hp⟩))

theorem mass_skip {B : Bool → Block} (x : Site) (n : Nat)
    (hempty : ∀ j : Nat, j < n → mult B (walk x (j+1)) = 0) :
    mass B x = mult B (walk x (n+1)) + mass B (walk x (n+1)) := by
  induction n generalizing x with
  | zero => exact mass_forward B x
  | succ n ih =>
    have hzero : mult B (forward x) = 0 := hempty 0 (by omega)
    rw [mass_forward, hzero, Nat.zero_add, walk]
    apply ih
    exact fun j hj => hempty (j+1) (by omega)

theorem mass_next {B : Bool → Block} {x y : Site} (h : Next B x y) :
    mass B x = mult B y + mass B y := by
  obtain ⟨n,rfl,_,h0⟩ := h
  exact mass_skip x n h0

theorem localLaw_iff_mass (B : Bool → Block) (A : Bool → Board) :
    LocalLaw B A ↔ ∀ x, 0 < mult B x → entry A x = bit (mass B x) := by
  constructor
  · intro h
    suffices aux : ∀ n, ∀ x, mass B x = n → 0 < mult B x →
        entry A x = bit (mass B x) from fun x => aux _ x rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hox
      rcases last_or_next B x with ht | ⟨y,hy⟩
      · rw [(h x hox).1 ht, mass_zero_of_last ht, bit_zero]
      · have he := mass_next hy
        have hp : 0 < mult B y := by obtain ⟨_,_,hp,_⟩ := hy; exact hp
        have hlt : mass B y < n := by omega
        rw [(h x hox).2 y hy, ih _ hlt y rfl hp, he, bit_add]
  · intro h x hx
    constructor
    · intro ht
      rw [h x hx, mass_zero_of_last ht, bit_zero]
    · intro y hy
      have hp : 0 < mult B y := by obtain ⟨_,_,hp,_⟩ := hy; exact hp
      rw [h x hx, h y hp, mass_next hy, bit_add]

def both {α : Type} (u v : α) : Bool → α
  | false => u
  | true => v

theorem boundary_iff_localLaw (w : Nat → Bool) (P cut : Nat) (aU aV : Board) :
    Northwest.Boundary w P cut aU aV ↔
      LocalLaw (both (U w cut) (Northwest.V w P cut)) (both aU aV) := by
  rw [Northwest.boundary_iff_boards, localLaw_iff_mass]
  constructor
  · rintro ⟨hu,hv⟩ ⟨side,p⟩ hp
    cases side with
    | false =>
      have h := hu p (((U w cut).support_iff p).mpr hp)
      simpa only [Northwest.initialU, Northwest.T, entry, mass, bit_add, both,
        Bool.not_false] using h.symm
    | true =>
      have h := hv p (((Northwest.V w P cut).support_iff p).mpr hp)
      simpa only [Northwest.initialV, Northwest.T, entry, mass, bit_add, both,
        Bool.not_true] using h.symm
  · intro h
    constructor
    · intro p hp
      have he := h (false,p) (((U w cut).support_iff _).mp hp)
      simpa only [Northwest.initialU, Northwest.T, entry, mass, bit_add, both,
        Bool.not_false] using he.symm
    · intro p hp
      have he := h (true,p) (((Northwest.V w P cut).support_iff _).mp hp)
      simpa only [Northwest.initialV, Northwest.T, entry, mass, bit_add, both,
        Bool.not_true] using he.symm

/-- The anchor and adjacent-support laws are together sufficient, not just
necessary, for any northwest word split into two legal blocks. -/
theorem consistentWord_iff_localLaw {P cut : Nat} {w : Nat → Bool}
    (hdir : (wordTrace w P).2 = .north) (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P)
    {aU aV : Board} (hu : (U w cut).Legal aU) (hv : (Northwest.V w P cut).Legal aV) :
    ConsistentWord P w ↔
      LocalLaw (both (U w cut) (Northwest.V w P cut)) (both aU aV) := by
  rw [Northwest.consistentWord_iff_sharedBoundary hdir hd hc hu hv,
    boundary_iff_localLaw]

/-- A wrong nearest-neighbour transition rules out consistency, regardless
of how the two rays continue beyond the pair. -/
theorem adjacent_obstruction {P cut : Nat} {w : Nat → Bool}
    (hdir : (wordTrace w P).2 = .north) (hd : wordDrift P w = (-2,2)) (hc : cut ≤ P)
    {aU aV : Board} (hu : (U w cut).Legal aU) (hv : (Northwest.V w P cut).Legal aV)
    {x y : Site} (hx : 0 < mult (both (U w cut) (Northwest.V w P cut)) x)
    (hxy : Next (both (U w cut) (Northwest.V w P cut)) x y)
    (hne : entry (both aU aV) x ≠
      (bit (mult (both (U w cut) (Northwest.V w P cut)) y) ^^ entry (both aU aV) y)) :
    ¬ ConsistentWord P w := by
  intro hw
  exact hne ((((consistentWord_iff_localLaw hdir hd hc hu hv).mp hw) x hx).2 y hxy)

end LangtonsAnt.PersistA.MergedInterlacing
