import LowSnapshots

/-!
# Remote marks cannot occur singly

A nonempty initially white stripe away from the initial and observed
head positions needs at least two black cells. Consequently every core
loses at least two marks to infinity. A mark distant in *both* coordinates
requires two distinct companions; this yields a stronger deficit.
-/
namespace LangtonsAnt.LowBlack
open BoardTrace

private theorem isolated (xs : List Point) (p : Point) (f : Point → Int)
    (hd : xs.Nodup) (hf : ∀ q, q ≠ p → f q = 0) :
    (xs.map f).sum = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.sum_cons,ih hn]
    by_cases he : x = p
    · subst x;simp [hx]
    · simp [hf x he,Ne.symm he]

private theorem ray_even (s : State) (b : Bool) {X : Int} (h : coord b s.pos ≠ X) :
    ray b X s % 2 = 0 := by
  by_cases hx : coord b s.pos < X
  · have := ray_before b X s hx;omega
  · have := ray_after b X s (by omega);omega

theorem stripe_partner (s : State) (n : Nat) (b : Bool) (p : Point)
    (h₀ : coord b s.pos ≠ coord b p) (hn : coord b (run s n).pos ≠ coord b p)
    (hwhite : ∀ q, coord b q = coord b p → s.board q = false)
    (hp : (run s n).board p = true) :
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ (run s n).board q = true := by
  apply Classical.byContradiction
  intro h
  let X := coord b p
  obtain ⟨xs,hd,hc⟩ := run_cover s n
  have hm := hc p (by rw [hp,hwhite p rfl];decide)
  have hv := isolated xs p (dye b X s.board (run s n).board) hd (by
    intro q hq
    by_cases he : coord b q = X
    · have hz : (run s n).board q = false :=
        Bool.eq_false_iff.mpr (fun hc' => h ⟨q,hq,he,hc'⟩)
      simp [dye,change,hz,hwhite q he]
    · simp [dye,delta,he])
  rw [ite_eq_left hm] at hv
  have hs : stripe b X s.board (run s n).board xs = checkerSign p := by
    change (xs.map _).sum = _
    rw [hv]
    simp [dye,change,delta,hp,hwhite p rfl,X]
  have hb := stripe_run b X s n hd hc
  rw [hs] at hb
  have h1 := ray_even s b h₀
  have h2 := ray_even (run s n) b hn
  change ray b X _ % 2 = 0 at h1 h2
  rcases checkerSign_eq_one_or_neg_one p with h | h <;> omega

namespace Cluster
variable {s : State} {k R : Nat} {c : Cluster s k}

structure Fence (c : Cluster s k) (R : Nat) : Prop where
  inside : ∀ q ∈ c.marks, q.1.natAbs ≤ R ∧ q.2.natAbs ≤ R
  partner : ∀ n, c.sel n → ∀ b p, R < (coord b p).natAbs → (run s n).board p = true →
    ∃ q, q ≠ p ∧ coord b q = coord b p ∧ (run s n).board q = true

theorem fenced (c : Cluster s k) (hf : FiniteSupport s.board) : ∃ R, c.Fence R := by
  obtain ⟨xs,hx⟩ := hf
  obtain ⟨R,hR⟩ := radius_list (s.pos :: c.pos :: (xs ++ c.marks))
  have bound (p : Point) (hp : p = s.pos ∨ p = c.pos ∨ p ∈ xs ∨ p ∈ c.marks) :
      p.1.natAbs ≤ R ∧ p.2.natAbs ≤ R :=
    hR _ (by simpa using hp)
  have hb (b : Bool) (p : Point) (hp : p = s.pos ∨ p = c.pos ∨ p ∈ xs ∨ p ∈ c.marks) :
      (coord b p).natAbs ≤ R := by
    have := bound p hp
    cases b <;> simp only [coord,Bool.false_eq_true,ite_true,ite_false] <;> omega
  refine ⟨R,fun q hq => bound q (by simp [hq]),?_⟩
  intro n hn b p hp hc
  refine stripe_partner s n b p ?_ ?_ ?_ hc
  · have := hb b s.pos (by simp);omega
  · rw [(c.pose n hn).1]
    have := hb b c.pos (by simp);omega
  · intro q he
    exact Bool.eq_false_iff.mpr (fun hq => by
      have := hb b q (by simp [hx q hq])
      omega)

theorem Fence.off (h : c.Fence R) (b : Bool) {p : Point} (hp : R < (coord b p).natAbs) :
    p ∉ c.marks := by
  intro hm
  have := h.inside _ hm
  cases b <;> simp only [coord,Bool.false_eq_true,ite_true,ite_false] at hp <;> omega

theorem Fence.pay_two (h : c.Fence R) {n : Nat} (hn : c.sel n) (b : Bool) {p : Point}
    (hfar : R < (coord b p).natAbs) (hp : (run s n).board p = true) :
    c.marks.length + 2 ≤ k := by
  obtain ⟨q,hne,hq,hb⟩ := h.partner n hn b p hfar hp
  have hm := h.off b hfar
  have hm' := h.off (p := q) b (by rw [hq];exact hfar)
  have hd : (q::p::c.marks).Nodup := by simp [hne,hm,hm',c.unique]
  exact c.size hn hd (by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact hb
    · exact hp
    · exact c.marked _ hn z hz)

theorem deficit (c : Cluster s k) (hf : FiniteSupport s.board) : c.marks.length + 2 ≤ k := by
  obtain ⟨R,hR⟩ := c.fenced hf
  obtain ⟨U,hU⟩ := c.stabilizes (square R)
  obtain ⟨V,hV⟩ := c.eventually_different
  obtain ⟨n,hn,hs⟩ := c.often (U+V)
  have hd : ∃ p, (run s n).board p ≠ c.core.board p := by
    apply Classical.byContradiction
    intro h
    exact hV n (by omega) (funext (fun p => Classical.byContradiction (fun he => h ⟨p,he⟩)))
  obtain ⟨p,hp⟩ := hd
  have hblack := (c.extra hs hp).1
  by_cases h : R < p.1.natAbs
  · exact hR.pay_two hs false h hblack
  · have h' : R < p.2.natAbs :=
      Nat.lt_of_not_le (fun he => hp (hU n (by omega) hs p (mem_square (by omega) he)))
    exact hR.pay_two hs true h' hblack

def Outside (R : Nat) (p : Point) : Prop := R < p.1.natAbs ∧ R < p.2.natAbs

theorem Fence.pay_corner (h : c.Fence R) {n : Nat} (hn : c.sel n) {p : Point}
    (hp : Outside R p) (hb : (run s n).board p = true)
    {xs : List Point} (hd : xs.Nodup)
    (hx : ∀ q ∈ xs, (run s n).board q = true ∧ q.1 ≠ p.1 ∧ q.2 ≠ p.2) :
    xs.length + 3 ≤ k := by
  obtain ⟨a,ha,hax,ha'⟩ := h.partner n hn false p hp.1 hb
  obtain ⟨b,hm,hby,hb'⟩ := h.partner n hn true p hp.2 hb
  change a.1 = p.1 at hax
  change b.2 = p.2 at hby
  have hx₁ : a ∉ xs := fun he => (hx a he).2.1 hax
  have hx₂ : b ∉ xs := fun he => (hx b he).2.2 hby
  have hx₃ : p ∉ xs := fun he => (hx p he).2.1 rfl
  have hne : a ≠ b := by
    intro he;subst b
    exact ha (Prod.ext hax hby)
  have hu : (a::b::p::xs).Nodup := by simp [hx₁,hx₂,hx₃,ha,hm,hne,hd]
  exact c.size hn hu (by
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · exact ha'
    · exact hb'
    · exact hb
    · exact (hx z hz).1)

theorem Fence.core_away (h : c.Fence R) {n : Nat} (hn : c.sel n) {p : Point}
    (hp : Outside R p) : ∀ q ∈ c.marks, (run s n).board q = true ∧ q.1 ≠ p.1 ∧ q.2 ≠ p.2 := by
  intro q hq
  have := h.inside _ hq
  unfold Outside at hp
  exact ⟨c.marked _ hn q hq,by omega,by omega⟩

end Cluster
end LangtonsAnt.LowBlack
