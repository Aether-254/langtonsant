import PassageSpacing

/-!
# Cheap cuts cannot have positive density without a replay collision

For a fixed charge K and any scaling D, even a selected sublist of low-cost
cuts fits in its first-entry time interval with additive slack cost K D.
Split short intervals from long ones. At the latest first-entry time t,
every selected cut is live. Those that still need an entry have cost at
most K-1 then. The remaining cuts have smaller first-entry times by at
least the short/long threshold. This pays for the induction's additive
slack. No unproved uniform bound on overlap is used.
-/
namespace LangtonsAnt.FinitePassage
open EastExcursionReplay DiagonalStrip

/-- Uniform additive slack. Deliberately very coarse; not an enumeration plan. -/
def cost : Nat → Nat → Nat
  | 0, _ => 0
  | K+1, D =>
    let L := cost K (2*D)
    L + D * (words (letters L) (K+1)).length

/-- Long-interval packing. L is exactly the additive slack available at
the previous stack depth, with the multiplier doubled. -/
theorem long_bound {s : State} {A : Int} {M N K D L lo : Nat}
    (hN : N ≤ M)
    (prev : ∀ n ≤ M, ∀ a b : Nat, ∀ xs : List Int, xs.Nodup →
      Cheap s A n K a b xs → 2*D * xs.length ≤ b-a + L) :
    ∀ hi : Nat, ∀ xs : List Int, xs.Nodup → Cheap s A N (K+1) lo hi xs →
    (∀ X ∈ xs, Late s N (first s X+L) X) → D * xs.length ≤ hi-lo+L := by
  intro hi
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    intro xs hn hc hlong
    by_cases hne : xs = []
    · simp [hne]
    let Z := xs.max hne
    have hz : Z ∈ xs := List.max_mem hne
    obtain ⟨_,hze,_,hzlo,hzhi⟩ := hc Z hz
    let t := first s Z
    have ht : t ≤ N := (first_spec hze).1
    have he : Z ≤ (run s t).pos.1 := (first_spec hze).2.1
    have hmax (X : Int) (hx : X ∈ xs) : X ≤ Z := List.le_max_of_mem hx
    obtain ⟨ys,zs,ny,nz,hl,hy,hz'⟩ := split_list xs (Late s N t) hn
    have renew (a : Nat) (ha : ∀ X ∈ ys, a ≤ first s X) :
        2 * (D * ys.length) ≤ t-a+L := by
      rw [← Nat.mul_assoc]
      apply prev t (by omega) a t ys ny
      intro X hx
      obtain ⟨hx',e,het,hen,hec⟩ := hy X hx
      have hg := stack_grows het hen hec
      obtain ⟨hxa,_,hxl,_⟩ := hc X hx'
      exact ⟨hxa,Int.le_trans (hmax X hx') he,by omega,ha X hx,first_mono (hmax X hx') hze⟩
    rw [hl,Nat.mul_add]
    by_cases hzempty : zs = []
    · have h := renew lo (fun X hx => (hc X (hy X hx).1).2.2.2.1)
      rw [hzempty,List.length_nil,Nat.mul_zero]
      dsimp [t] at *
      omega
    let W := zs.max hzempty
    have hw : W ∈ zs := List.max_mem hzempty
    obtain ⟨hw',hno⟩ := hz' W hw
    obtain ⟨_,hwe,_,hwlo,_⟩ := hc W hw'
    let d := first s W
    have gap : d + L < t := by
      obtain ⟨e,he₁,he₂,he₃⟩ := hlong W hw'
      by_cases ht' : t ≤ e
      · exact (hno ⟨e,ht',he₂,he₃⟩).elim
      · exact Nat.lt_of_le_of_lt he₁ (by omega)
    have hd : d < hi := Nat.lt_of_lt_of_le (by omega : d < t) hzhi
    have hzold : D * zs.length ≤ d-lo+L := by
      apply ih d hd zs nz
      · intro X hx
        obtain ⟨hxa,hxe,hxl,hxf,_⟩ := hc X (hz' X hx).1
        have hxw : X ≤ W := List.le_max_of_mem hx
        exact ⟨hxa,hxe,hxl,hxf,first_mono hxw hwe⟩
      · exact fun X hx => hlong X (hz' X hx).1
    have hynew := renew d (fun X hx => by
      obtain ⟨hx',hlate⟩ := hy X hx
      have hlt : W < X := by
        by_cases h : X ≤ W
        · exact (hno (hlate.up h hwe)).elim
        · omega
      exact first_mono (Int.le_of_lt hlt) (hc X hx').2.1)
    have hdt : t ≤ hi := hzhi
    have hld : lo ≤ d := hwlo
    omega

/-- Locality in lo and hi, rather than just a bound in terms of the
horizon N, is essential to the packing induction. -/
theorem cheap_bound {s : State} {A : Int} {M : Nat}
    (h₀ : s.pos.1 < A) (hD : DistinctThrough s A M) (K D : Nat) :
    ∀ N ≤ M, ∀ lo hi : Nat, ∀ xs : List Int, xs.Nodup →
      Cheap s A N K lo hi xs → D * xs.length ≤ hi-lo+cost K D := by
  induction K generalizing D with
  | zero =>
    intro N _ lo hi xs _ hc
    have hnil : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro X hx
      obtain ⟨ha,he,hk,_⟩ := hc X hx
      obtain ⟨e,he₁,he₂,he₃⟩ := crossing_after (s := s) (i := 0) (by omega)
        (show (run s 0).pos.1 < X from Int.lt_of_lt_of_le h₀ ha) he
      have := stack_grows he₁ he₂ he₃
      omega
    simp [hnil]
  | succ K ih =>
    intro N hN lo hi xs hn hc
    let L := cost K (2*D)
    obtain ⟨ys,zs,ny,nz,hl,hy,hz⟩ := split_list xs (fun X => Late s N (first s X+L) X) hn
    have h1 : D * ys.length ≤ hi-lo+L := long_bound hN (ih (2*D)) hi ys ny
      (fun X hx => hc X (hy X hx).1) (fun X hx => (hy X hx).2)
    have h2 : zs.length ≤ (words (letters L) (K+1)).length :=
      short_bound (lo := lo) (hi := hi) hD hN nz (fun X hx => hc X (hz X hx).1)
        (fun X hx => (hz X hx).2)
    have hh := Nat.mul_le_mul_left D h2
    rw [hl,Nat.mul_add,cost]
    change D * ys.length + D * zs.length ≤ hi-lo+(L+D*(words (letters L) (K+1)).length)
    omega

#print axioms long_bound
#print axioms cheap_bound
end LangtonsAnt.FinitePassage

