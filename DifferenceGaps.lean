import Std

set_option autoImplicit false

namespace DifferenceGaps

abbrev Potential (n : Nat) := Fin n → Int

structure Network (n : Nat) where
  edge : Fin n → Fin n → Prop
  cost : Fin n → Fin n → Int

variable {n : Nat} {G : Network n}

def Admissible (G : Network n) (x : Potential n) : Prop :=
  ∀ i j, G.edge i j → x i ≤ x j + G.cost i j

def Feasible (G : Network n) (lo hi x : Potential n) : Prop :=
  Admissible G x ∧ (∀ i, lo i ≤ x i) ∧ (∀ i, x i ≤ hi i)

def Tight (G : Network n) (x : Potential n) (i j : Fin n) : Prop :=
  G.edge i j ∧ x i = x j + G.cost i j

inductive Reach {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (i) : Reach r i i
  | cons {i j k} : r i j → Reach r j k → Reach r i k

namespace Reach

theorem trans {α : Type} {r : α → α → Prop} {i j k : α}
    (p : Reach r i j) (q : Reach r j k) : Reach r i k := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem reverse {α : Type} {r : α → α → Prop} {i j : α}
    (symm : ∀ {a b}, r a b → r b a) (p : Reach r i j) : Reach r j i := by
  induction p with
  | refl i => exact .refl i
  | cons e _ ih => exact ih.trans (.cons (symm e) (.refl _))

end Reach

def Block (G : Network n) (a : Potential n) (v i : Fin n) : Prop :=
  Reach (Tight G a) v i ∧ Reach (Tight G a) i v

private theorem diff_le_along {a x : Potential n} (hx : Admissible G x)
    {i j : Fin n} (path : Reach (Tight G a) i j) : x i - a i ≤ x j - a j := by
  induction path with
  | refl => omega
  | @cons i j k e _ ih =>
    have h := hx i j e.1
    have ht := e.2
    omega

private theorem tight_along_equal_diff {a x : Potential n} (hx : Admissible G x)
    {i j : Fin n} (path : Reach (Tight G a) i j) (h : x i - a i = x j - a j) :
    Reach (Tight G x) i j := by
  induction path with
  | refl i => exact .refl i
  | @cons i j k e path ih =>
    have hij := hx i j e.1
    have hjk := diff_le_along hx path
    have he := e.2
    exact .cons ⟨e.1, by omega⟩ (ih (by omega))

theorem block_difference_constant {a x : Potential n} (hx : Admissible G x)
    {v i : Fin n} (h : Block G a v i) : x v - a v = x i - a i := by
  have hv := diff_le_along hx h.1
  have hi := diff_le_along hx h.2
  omega

theorem block_invariant {a x : Potential n} (ha : Admissible G a) (hx : Admissible G x)
    (v i : Fin n) : Block G a v i ↔ Block G x v i := by
  constructor
  · intro h
    have he := block_difference_constant hx h
    exact ⟨tight_along_equal_diff hx h.1 he, tight_along_equal_diff hx h.2 he.symm⟩
  · intro h
    have he := block_difference_constant ha h
    exact ⟨tight_along_equal_diff ha h.1 he, tight_along_equal_diff ha h.2 he.symm⟩

noncomputable def indicator (p : Prop) : Int := by
  classical
  exact if p then 1 else 0

private def sumOn {α : Type} (vertices : List α) (f : α → Int) : Int :=
  (vertices.map f).sum

def total (f : Potential n) : Int := sumOn (List.finRange n) f

private theorem sumOn_add {α : Type} (s : List α) (f g : α → Int) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sumOn_zero {α : Type} (s : List α) : sumOn s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [sumOn, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem sumOn_le {α : Type} (s : List α) {f g : α → Int}
    (h : ∀ i ∈ s, f i ≤ g i) : sumOn s f ≤ sumOn s g := by
  induction s with
  | nil => simp [sumOn]
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun i hi => h i (by simp [hi]))
    simp only [sumOn, List.map_cons, List.sum_cons] at hs ⊢
    omega

private theorem sumOn_lt {α : Type} (s : List α) {f g : α → Int}
    (h : ∀ i ∈ s, f i ≤ g i) (hw : ∃ i, i ∈ s ∧ f i < g i) :
    sumOn s f < sumOn s g := by
  induction s with
  | nil => simp at hw
  | cons a s ih =>
    have ha := h a (by simp)
    have hs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (by simp [hi])
    obtain ⟨i, hi, hlt⟩ := hw
    rcases List.mem_cons.mp hi with rfl | hi
    · have ht := sumOn_le s hs
      simp only [sumOn, List.map_cons, List.sum_cons] at ht ⊢
      omega
    · have ht := ih hs ⟨i, hi, hlt⟩
      simp only [sumOn, List.map_cons, List.sum_cons] at ht ⊢
      omega

private theorem total_le {f g : Potential n} (h : ∀ i, f i ≤ g i) : total f ≤ total g :=
  sumOn_le _ (fun i _ => h i)

private theorem mem_vertices (i : Fin n) : i ∈ List.finRange n := by
  have h : i.val < (List.finRange n).length := by
    rw [List.length_finRange]
    exact i.isLt
  exact List.mem_of_getElem ((List.getElem_finRange h).trans (Fin.ext rfl))

private theorem total_lt {f g : Potential n} (h : ∀ i, f i ≤ g i)
    (hw : ∃ i, f i < g i) : total f < total g := by
  obtain ⟨i, hi⟩ := hw
  exact sumOn_lt _ (fun j _ => h j) ⟨i, mem_vertices i, hi⟩

private theorem exists_min_nat {α : Type} {P : α → Prop} (rank : α → Nat)
    (nonempty : ∃ i, P i) : ∃ v, P v ∧ ∀ i, P i → rank v ≤ rank i := by
  classical
  obtain ⟨i, hi⟩ := nonempty
  suffices ∀ k, (∃ i, P i ∧ rank i = k) → ∃ v, P v ∧ ∀ j, P j → rank v ≤ rank j by
    exact this (rank i) ⟨i, hi, rfl⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨i, hi, hr⟩
    by_cases smaller : ∃ j, P j ∧ rank j < k
    · obtain ⟨j, hj, hjk⟩ := smaller
      exact ih (rank j) hjk ⟨j, hj, rfl⟩
    · refine ⟨i, hi, ?_⟩
      intro j hj
      exact Nat.le_of_not_gt (fun hjk => smaller ⟨j, hj, by omega⟩)

private theorem terminal_block {α : Type} (r : α → α → Prop) (vertices : List α)
    (all : ∀ i, i ∈ vertices) {P : α → Prop} (nonempty : ∃ i, P i)
    (closed : ∀ {i j}, r i j → P i → P j) :
    ∃ v, P v ∧ ∀ i, Reach r v i → Reach r i v := by
  classical
  let size := fun v => sumOn vertices (fun i => indicator (Reach r v i))
  have nonneg (i : α) : 0 ≤ size i := by
    have hh : sumOn vertices (fun _ => 0) ≤ size i := by
      apply sumOn_le
      intro j _
      by_cases h : Reach r i j <;> simp [indicator, h]
    have hz := sumOn_zero vertices
    omega
  obtain ⟨v, hv, hmin⟩ := exists_min_nat (fun i => (size i).toNat) nonempty
  have forward {i j : α} (h : Reach r i j) (hi : P i) : P j := by
    induction h with
    | refl => exact hi
    | cons e _ ih => exact ih (closed e hi)
  refine ⟨v, hv, ?_⟩
  intro i hvi
  by_cases hback : Reach r i v
  · exact hback
  exfalso
  have hlt : size i < size v := by
    apply sumOn_lt
    · intro j _
      by_cases h : Reach r i j
      · simp [indicator, h, hvi.trans h]
      · by_cases hvj : Reach r v j <;> simp [indicator, h, hvj]
    · exact ⟨v, all v, by simp [indicator, hback, Reach.refl v]⟩
  have hle := hmin i (forward hvi hv)
  have hni := nonneg i
  omega

private theorem lift_closed {a : Potential n} (ha : Admissible G a) {P : Fin n → Prop}
    (closed : ∀ i j, Tight G a i j → P i → P j) :
    Admissible G (fun i => a i + indicator (P i)) := by
  classical
  intro i j e
  have he := ha i j e
  by_cases hi : P i <;> by_cases hj : P j
  · simp [indicator, hi, hj]
    omega
  · have hn : a i ≠ a j + G.cost i j := fun h => hj (closed i j ⟨e, h⟩ hi)
    simp [indicator, hi, hj]
    omega
  · simp [indicator, hi, hj]
    omega
  · simpa [indicator, hi, hj] using he

noncomputable def bump (G : Network n) (a x : Potential n) (v : Fin n) : Potential n :=
  fun i => x i + indicator (Block G a v i)

theorem bump_towards {a lo hi x y : Potential n} (ha : Admissible G a)
    (hx : Feasible G lo hi x) (hy : Feasible G lo hi y) (hxy : ∀ i, x i ≤ y i)
    (hne : x ≠ y) :
    ∃ v, Feasible G lo hi (bump G a x v) ∧
      (∀ i, x i ≤ bump G a x v i) ∧ (∀ i, bump G a x v i ≤ y i) ∧
      total x < total (bump G a x v) := by
  classical
  have hd : ∃ i, x i < y i := by
    by_cases h : ∃ i, x i < y i
    · exact h
    exfalso
    apply hne
    funext i
    have hle := hxy i
    have hn : ¬ x i < y i := fun hlt => h ⟨i, hlt⟩
    omega
  have closed {i j : Fin n} (e : Tight G x i j) (h : x i < y i) : x j < y j := by
    have hdiff := diff_le_along hy.1 (.cons e (.refl j))
    omega
  obtain ⟨v, hv, terminal⟩ := terminal_block (Tight G x) (List.finRange n)
    mem_vertices hd closed
  have stay {i j : Fin n} (h : Block G a v i) (e : Tight G x i j) :
      Block G a v j := by
    have hxi := (block_invariant ha hx.1 v i).mp h
    have hvj := hxi.1.trans (.cons e (.refl j))
    exact (block_invariant ha hx.1 v j).mpr ⟨hvj, terminal j hvj⟩
  have gap (i : Fin n) (h : Block G a v i) : x i < y i := by
    have hh := (block_invariant ha hx.1 v i).mp h
    have hdiff := diff_le_along hy.1 hh.1
    omega
  have lower (i : Fin n) : x i ≤ bump G a x v i := by
    by_cases h : Block G a v i <;> simp [bump, indicator, h] <;> omega
  have upper (i : Fin n) : bump G a x v i ≤ y i := by
    by_cases h : Block G a v i
    · have hg := gap i h
      simp [bump, indicator, h]
      omega
    · simpa [bump, indicator, h] using hxy i
  have accepted : Admissible G (bump G a x v) :=
    lift_closed hx.1 (fun _ _ e h => stay h e)
  have hself : Block G a v v := ⟨.refl v, .refl v⟩
  have strict : x v < bump G a x v v := by simp [bump, indicator, hself] <;> omega
  exact ⟨v, ⟨accepted, fun i => Int.le_trans (hx.2.1 i) (lower i),
    fun i => Int.le_trans (upper i) (hy.2.2 i)⟩, lower, upper, total_lt lower ⟨v, strict⟩⟩

def Move (G : Network n) (a lo hi x y : Potential n) : Prop :=
  Feasible G lo hi x ∧ Feasible G lo hi y ∧
    ∃ v, y = bump G a x v ∨ x = bump G a y v

private theorem move_symm {a lo hi x y : Potential n} (h : Move G a lo hi x y) :
    Move G a lo hi y x := by
  obtain ⟨hx, hy, v, hv⟩ := h
  exact ⟨hy, hx, v, hv.symm⟩

private theorem monotone_path {a lo hi x y : Potential n} (ha : Admissible G a)
    (hx : Feasible G lo hi x) (hy : Feasible G lo hi y) (hxy : ∀ i, x i ≤ y i) :
    Reach (Move G a lo hi) x y := by
  classical
  by_cases h : x = y
  · subst y
    exact .refl x
  · obtain ⟨v, hb, _, hby, hlt⟩ := bump_towards ha hx hy hxy h
    exact .cons ⟨hx, hb, v, Or.inl rfl⟩ (monotone_path ha hb hy hby)
  termination_by (total y - total x).toNat
  decreasing_by
    have hle := total_le hby
    omega

private theorem feasible_min {lo hi x y : Potential n} (hx : Feasible G lo hi x)
    (hy : Feasible G lo hi y) : Feasible G lo hi (fun i => min (x i) (y i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j e
    have hxi := hx.1 i j e
    have hyi := hy.1 i j e
    change min (x i) (y i) ≤ min (x j) (y j) + G.cost i j
    omega
  · intro i
    have hxi := hx.2.1 i
    have hyi := hy.2.1 i
    change lo i ≤ min (x i) (y i)
    omega
  · intro i
    have hxi := hx.2.2 i
    change min (x i) (y i) ≤ hi i
    omega

theorem reconfiguration {a lo hi x y : Potential n} (ha : Admissible G a)
    (hx : Feasible G lo hi x) (hy : Feasible G lo hi y) :
    Reach (Move G a lo hi) x y := by
  have hm := feasible_min hx hy
  have mx := monotone_path ha hm hx (fun i => by omega)
  have my := monotone_path ha hm hy (fun i => by omega)
  exact (mx.reverse move_symm).trans my

def score (w x : Potential n) : Int := total (fun i => w i * x i)

noncomputable def blockWeight (G : Network n) (a w : Potential n) (v : Fin n) : Int :=
  score w (fun i => indicator (Block G a v i))

theorem score_bump (a w x : Potential n) (v : Fin n) :
    score w (bump G a x v) = score w x + blockWeight G a w v := by
  unfold blockWeight
  unfold score bump total
  simp only [Int.mul_add, sumOn_add]

private theorem path_crosses {α : Type} {r : α → α → Prop} (f : α → Int) {x y : α}
    (path : Reach r x y) (t : Int) (hx : f x ≤ t) (hy : t < f y) :
    ∃ p q, r p q ∧ f p ≤ t ∧ t < f q := by
  induction path with
  | refl => omega
  | @cons i j k e _ ih =>
    by_cases hj : f j ≤ t
    · exact ih hj hy
    · exact ⟨i, j, e, hx, by omega⟩

/-- Across every cut separating two feasible scores in a box, feasible scores
    bracketing the cut can be found at distance at most `B`. -/
def UniversalBound (G : Network n) (w : Potential n) (B : Nat) : Prop :=
  ∀ (lo hi x y : Potential n) (t : Int),
    Feasible G lo hi x → Feasible G lo hi y → score w x ≤ t → t < score w y →
    ∃ p q, Feasible G lo hi p ∧ Feasible G lo hi q ∧
      score w p ≤ t ∧ t < score w q ∧ score w q - score w p ≤ (B : Int)

/-- The scores of `p` and `q` occur consecutively in the sorted projection. -/
def AdjacentScores (G : Network n) (w lo hi p q : Potential n) : Prop :=
  Feasible G lo hi p ∧ Feasible G lo hi q ∧ score w p < score w q ∧
    ∀ z, Feasible G lo hi z → score w z ≤ score w p ∨ score w q ≤ score w z

theorem bound_iff_adjacent {w : Potential n} {B : Nat} :
    UniversalBound G w B ↔ ∀ lo hi p q, AdjacentScores G w lo hi p q →
      score w q - score w p ≤ (B : Int) := by
  constructor
  · intro bounded lo hi p q h
    obtain ⟨hp, hq, hlt, adjacent⟩ := h
    obtain ⟨s, t, hs, ht, hsp, hpt, hst⟩ :=
      bounded lo hi p q (score w p) hp hq (Int.le_refl _) hlt
    rcases adjacent t ht with htle | hqle <;> omega
  · intro bounded lo hi x y t hx hy hxt hty
    let Below := fun p => Feasible G lo hi p ∧ score w p ≤ t
    let Above := fun q => Feasible G lo hi q ∧ t < score w q
    obtain ⟨p, ⟨hp, hpt⟩, bestBelow⟩ := exists_min_nat (P := Below)
      (fun z => (t - score w z).toNat) ⟨x, hx, hxt⟩
    obtain ⟨q, ⟨hq, htq⟩, bestAbove⟩ := exists_min_nat (P := Above)
      (fun z => (score w z - t).toNat) ⟨y, hy, hty⟩
    have adjacent : AdjacentScores G w lo hi p q := by
      refine ⟨hp, hq, by omega, ?_⟩
      intro z hz
      by_cases hzt : score w z ≤ t
      · left
        have h := bestBelow z ⟨hz, hzt⟩
        omega
      · right
        have h := bestAbove z ⟨hz, by omega⟩
        omega
    exact ⟨p, q, hp, hq, hpt, htq, bounded lo hi p q adjacent⟩

private theorem upper_bound {a w : Potential n} (ha : Admissible G a) {B : Nat}
    (hw : ∀ v, (blockWeight G a w v).natAbs ≤ B) : UniversalBound G w B := by
  intro lo hi x y t hx hy hxt hty
  obtain ⟨p, q, hmove, hp, hq⟩ := path_crosses (score w) (reconfiguration ha hx hy) t hxt hty
  obtain ⟨hfp, hfq, v, hstep⟩ := hmove
  refine ⟨p, q, hfp, hfq, hp, hq, ?_⟩
  have hb := hw v
  rcases hstep with h | h
  · have hs := score_bump (G := G) a w p v
    rw [← h] at hs
    omega
  · have hs := score_bump (G := G) a w q v
    rw [← h] at hs
    omega

/-- A box can isolate exactly two admissible potentials with the designated block as
    their difference. The witness works for an arbitrary admissible anchor. -/
theorem isolating_box {a : Potential n} (ha : Admissible G a) (v : Fin n) :
    ∃ lo hi, Feasible G lo hi lo ∧ Feasible G lo hi hi ∧ hi = bump G a lo v ∧
      ∀ z, Feasible G lo hi z → z = lo ∨ z = hi := by
  classical
  let P := fun i => Reach (Tight G a) v i
  let Q := fun i => P i ∧ ¬ Reach (Tight G a) i v
  let lo := fun i => a i + indicator (Q i)
  let hi := fun i => a i + indicator (P i)
  have loOk : Admissible G lo := by
    apply lift_closed ha
    intro i j e h
    have hstep : Reach (Tight G a) i j := .cons e (.refl j)
    exact ⟨h.1.trans hstep, fun hj => h.2 (hstep.trans hj)⟩
  have hiOk : Admissible G hi := by
    apply lift_closed ha
    intro i j e h
    exact h.trans (.cons e (.refl j))
  have hlohi : hi = bump G a lo v := by
    funext i
    have hb : Block G a v i ↔ P i ∧ Reach (Tight G a) i v := Iff.rfl
    have hQ : Q i ↔ P i ∧ ¬ Reach (Tight G a) i v := Iff.rfl
    change a i + indicator (P i) = (a i + indicator (Q i)) + indicator (Block G a v i)
    by_cases hp : P i <;> by_cases hr : Reach (Tight G a) i v <;>
      simp [indicator, hb, hQ, hp, hr]
  have bound (i : Fin n) : lo i ≤ hi i := by
    rw [hlohi]
    by_cases h : Block G a v i <;> simp [bump, indicator, h] <;> omega
  refine ⟨lo, hi, ⟨loOk, fun _ => Int.le_refl _, bound⟩,
    ⟨hiOk, bound, fun _ => Int.le_refl _⟩, hlohi, ?_⟩
  intro z hz
  have sameDiff (i : Fin n) (h : Block G a v i) : z i - lo i = z v - lo v := by
    have hz' := block_difference_constant hz.1 h
    have hlo' := block_difference_constant loOk h
    omega
  have other (i : Fin n) (h : ¬Block G a v i) : z i = lo i ∧ hi i = lo i := by
    have eq : hi i = lo i := by rw [hlohi]; simp [bump, indicator, h]
    have hl := hz.2.1 i
    have hu := hz.2.2 i
    exact ⟨by omega, eq⟩
  have self : Block G a v v := ⟨.refl v, .refl v⟩
  have step (i : Fin n) (h : Block G a v i) : hi i = lo i + 1 := by
    rw [hlohi]
    simp [bump, indicator, h]
  have hl := hz.2.1 v
  have hu := hz.2.2 v
  have hs := step v self
  by_cases hv : z v = lo v
  · left
    funext i
    by_cases h : Block G a v i
    · have hd := sameDiff i h
      omega
    · exact (other i h).1
  · right
    funext i
    by_cases h : Block G a v i
    · have hd := sameDiff i h
      have hsi := step i h
      omega
    · exact (other i h).1.trans (other i h).2.symm

private theorem adjacent_of_only {w lo hi p q : Potential n}
    (hp : Feasible G lo hi p) (hq : Feasible G lo hi q) (hlt : score w p < score w q)
    (only : ∀ z, Feasible G lo hi z → z = p ∨ z = q) : AdjacentScores G w lo hi p q := by
  refine ⟨hp, hq, hlt, ?_⟩
  intro z hz
  rcases only z hz with rfl | rfl
  · exact Or.inl (Int.le_refl _)
  · exact Or.inr (Int.le_refl _)

theorem block_gap_or_zero {a w : Potential n} (ha : Admissible G a) (v : Fin n) :
    blockWeight G a w v = 0 ∨ ∃ lo hi p q, AdjacentScores G w lo hi p q ∧
      score w q - score w p = ((blockWeight G a w v).natAbs : Int) := by
  by_cases hz : blockWeight G a w v = 0
  · exact Or.inl hz
  right
  obtain ⟨lo, hi, hlo, hhi, hbump, only⟩ := isolating_box ha v
  have hs := score_bump (G := G) a w lo v
  rw [← hbump] at hs
  by_cases h : score w lo < score w hi
  · exact ⟨lo, hi, lo, hi, adjacent_of_only hlo hhi h only, by omega⟩
  · have adjacent : AdjacentScores G w lo hi hi lo :=
      adjacent_of_only hhi hlo (by omega) (fun z hz' => (only z hz').symm)
    exact ⟨lo, hi, hi, lo, adjacent, by omega⟩

/-- The exact uniform upper bound on adjacent gaps is the largest absolute net
    weight of a tight strongly connected component. The equivalence also covers
    zero vertices and constant projections. -/
theorem uniform_gap_iff {a w : Potential n} (ha : Admissible G a) (B : Nat) :
    UniversalBound G w B ↔ ∀ v, (blockWeight G a w v).natAbs ≤ B := by
  constructor
  · intro hB v
    rcases block_gap_or_zero (w := w) ha v with hz | ⟨lo, hi, p, q, adjacent, hgap⟩
    · omega
    · have hb := bound_iff_adjacent.mp hB lo hi p q adjacent
      omega
  · exact upper_bound ha

/-- An adjacent-score bound holds uniformly over all boxes exactly when every
    block's absolute net weight satisfies it. -/
theorem uniform_adjacent_gap_iff {a w : Potential n} (ha : Admissible G a) (B : Nat) :
    (∀ lo hi p q, AdjacentScores G w lo hi p q → score w q - score w p ≤ (B : Int)) ↔
      ∀ v, (blockWeight G a w v).natAbs ≤ B :=
  bound_iff_adjacent.symm.trans (uniform_gap_iff ha B)

/-- All scores within any one box have the same residue modulo `d`, expressed
    by divisibility so that `d = 0` also covers constant projections. -/
def UniversalCongruence (G : Network n) (w : Potential n) (d : Int) : Prop :=
  ∀ (lo hi x y : Potential n), Feasible G lo hi x → Feasible G lo hi y →
    d ∣ score w y - score w x

private theorem path_dvd {α : Type} {r : α → α → Prop} {d : Int} (f : α → Int)
    (edge_dvd : ∀ {i j}, r i j → d ∣ f j - f i) {x y : α}
    (path : Reach r x y) : d ∣ f y - f x := by
  induction path with
  | refl i => exact ⟨0, by simp⟩
  | @cons i j k e _ ih =>
    obtain ⟨m, hm⟩ := edge_dvd e
    obtain ⟨p, hp⟩ := ih
    refine ⟨m + p, ?_⟩
    rw [Int.mul_add]
    omega

theorem uniform_congruence_iff {a w : Potential n} (ha : Admissible G a) (d : Int) :
    UniversalCongruence G w d ↔ ∀ v, d ∣ blockWeight G a w v := by
  constructor
  · intro h v
    obtain ⟨lo, hi, hlo, hhi, hbump, _⟩ := isolating_box ha v
    obtain ⟨k, hk⟩ := h lo hi lo hi hlo hhi
    have hs := score_bump (G := G) a w lo v
    rw [← hbump] at hs
    exact ⟨k, by omega⟩
  · intro h lo hi x y hx hy
    apply path_dvd (score w) _ (reconfiguration ha hx hy)
    intro p q hmove
    obtain ⟨_, _, v, hstep⟩ := hmove
    obtain ⟨k, hk⟩ := h v
    rcases hstep with h' | h'
    · have hs := score_bump (G := G) a w p v
      rw [← h'] at hs
      exact ⟨k, by omega⟩
    · have hs := score_bump (G := G) a w q v
      rw [← h'] at hs
      refine ⟨-k, ?_⟩
      rw [Int.mul_neg]
      omega

/-- All nontrivial score progressions have one prescribed step precisely when
    every nonzero block weight has that magnitude. -/
theorem uniform_step_iff {a w : Potential n} (ha : Admissible G a) (d : Nat) :
    (∀ lo hi p q, AdjacentScores G w lo hi p q → score w q - score w p = (d : Int)) ↔
      ∀ v, blockWeight G a w v = 0 ∨ (blockWeight G a w v).natAbs = d := by
  constructor
  · intro exactStep v
    rcases block_gap_or_zero (w := w) ha v with hz | ⟨lo, hi, p, q, adjacent, hgap⟩
    · exact Or.inl hz
    · have h := exactStep lo hi p q adjacent
      exact Or.inr (by omega)
  · intro hw lo hi p q adjacent
    have blockBound (v : Fin n) : (blockWeight G a w v).natAbs ≤ d := by
      rcases hw v with hz | hn <;> omega
    have blockDvd (v : Fin n) : (d : Int) ∣ blockWeight G a w v := by
      rcases hw v with hz | hn
      · rw [hz]
        exact Int.dvd_zero _
      · by_cases hs : 0 ≤ blockWeight G a w v
        · have he : blockWeight G a w v = (d : Int) := by omega
          rw [he]
          exact Int.dvd_refl _
        · have he : blockWeight G a w v = -(d : Int) := by omega
          rw [he]
          exact Int.dvd_neg.mpr (Int.dvd_refl _)
    have upper := (uniform_adjacent_gap_iff ha d).mpr blockBound lo hi p q adjacent
    have dvd := (uniform_congruence_iff ha (d : Int)).mpr blockDvd lo hi p q adjacent.1 adjacent.2.1
    have pos : 0 < score w q - score w p := by
      have hs := adjacent.2.2.1
      omega
    exact Int.le_antisymm upper (Int.le_of_dvd pos dvd)

#print axioms block_invariant
#print axioms reconfiguration
#print axioms isolating_box
#print axioms uniform_adjacent_gap_iff
#print axioms uniform_congruence_iff
#print axioms uniform_step_iff

end DifferenceGaps
