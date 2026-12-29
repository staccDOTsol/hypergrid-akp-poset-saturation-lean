/-
  Universal sharp linear lower bound for induced poset saturation of A_k * P
  and P * A_k in the hypergrid [t]^n:

    (t - 1) * n + 1 <= sat*([t]^n, A_k * P)   and
    (t - 1) * n + 1 <= sat*([t]^n, P * A_k)

  for ALL t >= 2, ALL n >= 1, ALL k >= 2, and ALL finite posets P (including
  the empty poset).

  Corollaries for all t >= 2, n >= 1:
  - Forks V_k = A_k * K_1 and dual forks Lambda_k = K_1 * A_k (all k >= 2):
    (t - 1) * n + 1 <= sat*([t]^n, V_k), sat*([t]^n, Lambda_k).
  - Complete bipartite posets K_{r, s} = A_r * A_s (all max(r, s) >= 2):
    (t - 1) * n + 1 <= sat*([t]^n, K_{r, s}).
  - Antichains A_k (all k >= 2): (t - 1) * n + 1 <= sat*([t]^n, A_k)
    (direct Dilworth-free proof matching Proposition 4 of arXiv:2604.12641).
  - Complete multipartite posets K_{n_1, ..., n_r} whenever the top or bottom
    layer has size >= 2.
  - Exact tightness for A_2, V_2, and Lambda_2 on [t]^n: an explicit canonical
    maximal chain of size (t - 1) * n + 1 is induced-A_2-saturated and
    induced-V_2-saturated (and its reversal is induced-Lambda_2-saturated),
    proving sat*([t]^n, A_2) = sat*([t]^n, V_2) = sat*([t]^n, Lambda_2)
    = (t - 1) * n + 1 exactly for all t >= 2 and n >= 1.

  Orientation: posetSum P Q places P strictly above Q (matching
  arXiv:2509.10294v1). Since both A_k * P and P * A_k are proved, the main
  lower bound is symmetric under either linear-sum convention.

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero
  Mathlib, zero Std, zero set_option, zero sorry, zero native_decide;
  standard axioms only: propext, Classical.choice, Quot.sound).

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace HypergridAkPSat

-- ============================================================================
-- Section 0: Small Init-only List.Nodup and Fin Helpers
-- ============================================================================

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact han (hinj x a heq ▸ hx)

theorem nodup_map_on {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) has⟩
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact han (hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) heq ▸ hx)

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    rw [List.filter_cons]
    cases hp : p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

theorem nodup_flatMap_pair {α β : Type} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hfx : ∀ x ∈ xs, (f x).Nodup)
    (hdisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b, b ∈ f x → b ∉ f y) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hxs
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr
      ⟨hfx a (List.mem_cons_self ..),
       ih has (fun x hx => hfx x (List.mem_cons_of_mem a hx))
         (fun x hx y hy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)),
       fun b1 hb1 b2 hb2 heq => ?_⟩
    subst heq
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb2
    exact hdisj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy)
      (fun e => han (e ▸ hy)) b1 hb1 hby

theorem erase_length_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (h : a ∈ l) : (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    rw [List.erase_cons]
    by_cases hba : b = a
    · subst hba; simp
    · have hbeq : (b == a) = false := beq_false_of_ne hba
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have ha' : a ∈ bs := (List.mem_cons.mp h).resolve_left (fun e => hba e.symm)
      have := ih ha'; omega

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l2.erase a := fun x hx =>
      List.mem_erase_of_ne (fun e : x = a => han (e ▸ hx)) |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have h1 := ih has hsub'
    have h2 := erase_length_of_mem ha2
    simp only [List.length_cons]; omega

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true, List.length_cons] <;> omega

theorem sum_le_of_le {α : Type} {f g : α → Nat} {l : List α}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sum_add_const {α : Type} (f : α → Nat) (l : List α) :
    (l.map (fun x => f x + 1)).sum = (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

theorem length_flatMap_eq_sum {α β : Type} (f : β → List α) (l : List β) :
    (l.flatMap f).length = (l.map (fun y => (f y).length)).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem length_le_sum_flatMap {α β : Type} {xs : List α} {ys : List β} {f : β → List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, ∃ y ∈ ys, x ∈ f y) :
    xs.length ≤ (ys.map (fun y => (f y).length)).sum := by
  classical
  have h1 : xs.length ≤ (ys.flatMap f).length :=
    length_le_of_subset_nodup hnd (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hsub x hx
      exact List.mem_flatMap.mpr ⟨y, hy, hxy⟩)
  have h2 := length_flatMap_eq_sum f ys
  omega

theorem sum_disjoint_sub_length {α β : Type} [DecidableEq α]
    {ys : List β} {F : List α} {f : β → List α}
    (hynd : ys.Nodup)
    (hfnd : ∀ y ∈ ys, (f y).Nodup)
    (hfsub : ∀ y ∈ ys, ∀ x ∈ f y, x ∈ F)
    (hfdisj : ∀ y1 ∈ ys, ∀ y2 ∈ ys, y1 ≠ y2 → ∀ x, x ∈ f y1 → x ∉ f y2) :
    (ys.map (fun y => (f y).length)).sum ≤ F.length := by
  have hnd : (ys.flatMap f).Nodup := nodup_flatMap_pair hynd hfnd hfdisj
  have hsub : ∀ x ∈ ys.flatMap f, x ∈ F := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
    exact hfsub y hy x hxy
  have h1 := length_le_of_subset_nodup hnd hsub
  have h2 := length_flatMap_eq_sum f ys
  omega

theorem exists_min_nat {α : Type} (Q : α → Prop) (score : α → Nat)
    {x0 : α} (hx0 : Q x0) :
    ∃ y : α, Q y ∧ ∀ z : α, Q z → score y ≤ score z := by
  have haux : ∀ m : Nat, (∃ x, Q x ∧ score x ≤ m) →
      ∃ y, Q y ∧ ∀ z, Q z → score y ≤ score z := by
    intro m
    induction m with
    | zero =>
      intro ⟨x, hx, hle⟩
      exact ⟨x, hx, fun z _ => Nat.le_trans hle (Nat.zero_le _)⟩
    | succ m ih =>
      intro ⟨x, hx, hle⟩
      by_cases hex : ∃ w, Q w ∧ score w ≤ m
      · exact ih hex
      · refine ⟨x, hx, fun z hz => ?_⟩
        by_cases hzm : score z ≤ m
        · exact absurd ⟨z, hz, hzm⟩ hex
        · omega
  exact haux (score x0) ⟨x0, hx0, Nat.le_refl _⟩

theorem exists_max_in_list {α : Type} (score : α → Nat) {l : List α} (hne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, score y ≤ score x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by
        rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
    | cons b bs =>
      obtain ⟨m, hm, hmax⟩ := ih (by simp)
      by_cases ham : score m ≤ score a
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax y hy') ham
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'

theorem fin_eq_of_val_eq {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b :=
  Fin.ext h

def sumFin : ∀ {n : Nat}, (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f i.succ)

theorem sumFin_le_of_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => by dsimp [sumFin]; exact Nat.le_refl 0
  | _ + 1, _, _, h => by
    dsimp [sumFin]
    exact Nat.add_le_add (h _) (sumFin_le_of_le (fun i => h i.succ))

theorem sumFin_lt_of_le_of_exists_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFin f < sumFin g
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | _ + 1, f, g, hle, ⟨i, hi⟩ => by
    cases i using Fin.cases with
    | zero =>
      dsimp [sumFin]
      exact Nat.add_lt_add_of_lt_of_le hi (sumFin_le_of_le (fun j => hle j.succ))
    | succ j =>
      dsimp [sumFin]
      exact Nat.add_lt_add_of_le_of_lt (hle ⟨0, Nat.zero_lt_succ _⟩)
        (sumFin_lt_of_le_of_exists_lt (fun k => hle k.succ) ⟨j, hi⟩)

-- ============================================================================
-- Section 1: Hypergrid [t]^n (represented as Fin n -> Fin t)
-- ============================================================================

abbrev GridN (t n : Nat) : Type := Fin n → Fin t

def gLe {t n : Nat} (A B : GridN t n) : Prop :=
  ∀ i : Fin n, (A i).val ≤ (B i).val

def gLt {t n : Nat} (A B : GridN t n) : Prop :=
  gLe A B ∧ A ≠ B

theorem gExt {t n : Nat} {A B : GridN t n} (h : ∀ i : Fin n, A i = B i) : A = B :=
  funext h

theorem gLe_refl {t n : Nat} (A : GridN t n) : gLe A A := fun _ => Nat.le_refl _

theorem gLe_antisymm {t n : Nat} {A B : GridN t n} (h1 : gLe A B) (h2 : gLe B A) : A = B :=
  gExt (fun i => Fin.ext (Nat.le_antisymm (h1 i) (h2 i)))

theorem gLe_trans {t n : Nat} {A B C : GridN t n} (h1 : gLe A B) (h2 : gLe B C) : gLe A C :=
  fun i => Nat.le_trans (h1 i) (h2 i)

theorem gLt_ne {t n : Nat} {A B : GridN t n} (h : gLt A B) : A ≠ B := h.2

theorem gLt_irrefl {t n : Nat} (A : GridN t n) : ¬ gLt A A := fun h => h.2 rfl

theorem gLt_of_gLe_of_gLt {t n : Nat} {A B C : GridN t n} (h1 : gLe A B) (h2 : gLt B C) : gLt A C :=
  ⟨gLe_trans h1 h2.1, fun e => h2.2 (gLe_antisymm h2.1 (e ▸ h1))⟩

theorem gLt_of_gLt_of_gLe {t n : Nat} {A B C : GridN t n} (h1 : gLt A B) (h2 : gLe B C) : gLt A C :=
  ⟨gLe_trans h1.1 h2, fun e => h1.2 (gLe_antisymm h1.1 (e ▸ h2))⟩

theorem gLt_trans {t n : Nat} {A B C : GridN t n} (h1 : gLt A B) (h2 : gLt B C) : gLt A C :=
  gLt_of_gLt_of_gLe h1 h2.1

def gSum {t n : Nat} (A : GridN t n) : Nat := sumFin (fun i => (A i).val)

theorem gSum_lt_of_gLt {t n : Nat} {A B : GridN t n} (h : gLt A B) : gSum A < gSum B := by
  have hex : ∃ i : Fin n, (A i).val < (B i).val := by
    by_cases he : ∃ i : Fin n, (A i).val < (B i).val
    · exact he
    · exfalso
      apply h.2
      apply gExt; intro i
      have h1 := h.1 i
      have h2 : ¬ (A i).val < (B i).val := fun hl => he ⟨i, hl⟩
      exact Fin.ext (by omega)
  exact sumFin_lt_of_le_of_exists_lt h.1 hex

def gTop (t n : Nat) (ht : 1 ≤ t) : GridN t n := fun _ => ⟨t - 1, by omega⟩

def gBot (t n : Nat) (ht : 1 ≤ t) : GridN t n := fun _ => ⟨0, by omega⟩

theorem gLe_top {t n : Nat} (ht : 1 ≤ t) (A : GridN t n) : gLe A (gTop t n ht) :=
  fun i => by dsimp [gTop]; have := (A i).isLt; omega

theorem gBot_le {t n : Nat} (ht : 1 ≤ t) (A : GridN t n) : gLe (gBot t n ht) A :=
  fun _ => Nat.zero_le _

def gSet {t n : Nat} (A : GridN t n) (i : Fin n) (v : Fin t) : GridN t n :=
  fun j => if j = i then v else A j

theorem gSet_self {t n : Nat} (A : GridN t n) (i : Fin n) (v : Fin t) :
    gSet A i v i = v := by simp [gSet]

theorem gSet_ne {t n : Nat} (A : GridN t n) {i j : Fin n} (v : Fin t) (hji : j ≠ i) :
    gSet A i v j = A j := by simp [gSet, hji]

theorem gLt_gSet_of_lt {t n : Nat} {A : GridN t n} {i : Fin n} {v : Fin t}
    (hv : v.val < (A i).val) : gLt (gSet A i v) A := by
  refine ⟨fun j => ?_, fun he => ?_⟩
  · by_cases hji : j = i
    · rw [hji, gSet_self]; omega
    · rw [gSet_ne A v hji]; exact Nat.le_refl _
  · have := congrArg (fun f : GridN t n => (f i).val) he
    simp [gSet] at this; omega

def gRev {t n : Nat} (A : GridN t n) : GridN t n :=
  fun i => ⟨t - 1 - (A i).val, by have := (A i).isLt; omega⟩

theorem gRev_invol {t n : Nat} (A : GridN t n) : gRev (gRev A) = A := by
  apply gExt; intro i; apply Fin.ext
  dsimp [gRev]; have := (A i).isLt; omega

theorem gRev_inj {t n : Nat} {A B : GridN t n} (h : gRev A = gRev B) : A = B := by
  have := congrArg gRev h
  rwa [gRev_invol, gRev_invol] at this

theorem gLe_gRev_iff {t n : Nat} {A B : GridN t n} :
    gLe (gRev B) (gRev A) ↔ gLe A B := by
  constructor
  · intro h i; have hi := h i; dsimp [gRev] at hi; have := (A i).isLt; have := (B i).isLt; omega
  · intro h i; have hi := h i; dsimp [gRev]; have := (A i).isLt; have := (B i).isLt; omega

-- ============================================================================
-- Section 2: Finite Posets and Hypergrid Induced Saturation
-- ============================================================================

structure FinPoset where
  size : Nat
  le : Fin size → Fin size → Prop
  refl : ∀ a, le a a
  antisymm : ∀ a b, le a b → le b a → a = b
  trans : ∀ a b c, le a b → le b c → le a c

def IsPosetIso (P Q : FinPoset) : Prop :=
  ∃ (e : Fin P.size → Fin Q.size) (inv : Fin Q.size → Fin P.size),
    (∀ a, inv (e a) = a) ∧ (∀ b, e (inv b) = b) ∧
    ∀ a b, P.le a b ↔ Q.le (e a) (e b)

theorem isPosetIso_symm {P Q : FinPoset} (h : IsPosetIso P Q) : IsPosetIso Q P := by
  obtain ⟨e, inv, h1, h2, h3⟩ := h
  exact ⟨inv, e, h2, h1, fun a b => by rw [h3 (inv a) (inv b), h2, h2]⟩

theorem isPosetIso_trans {P Q R : FinPoset} (h1 : IsPosetIso P Q) (h2 : IsPosetIso Q R) :
    IsPosetIso P R := by
  obtain ⟨e1, i1, hl1, hr1, hm1⟩ := h1
  obtain ⟨e2, i2, hl2, hr2, hm2⟩ := h2
  exact ⟨fun a => e2 (e1 a), fun c => i1 (i2 c),
    fun a => by dsimp only; rw [hl2, hl1], fun c => by dsimp only; rw [hr1, hr2],
    fun a b => (hm1 a b).trans (hm2 (e1 a) (e1 b))⟩

def emptyPoset : FinPoset where
  size := 0
  le a _ := a.elim0
  refl a := a.elim0
  antisymm a _ _ _ := a.elim0
  trans a _ _ _ _ := a.elim0

def pointPoset : FinPoset where
  size := 1
  le _ _ := True
  refl _ := trivial
  antisymm a b _ _ := Fin.ext (by omega)
  trans _ _ _ _ _ := trivial

def antichainPoset (k : Nat) : FinPoset where
  size := k
  le a b := a = b
  refl _ := rfl
  antisymm _ _ h _ := h
  trans _ _ _ h1 h2 := h1.trans h2

-- Linear sum posetSum P Q places P strictly ABOVE Q (matching arXiv:2509.10294v1)
def posetSum (P Q : FinPoset) : FinPoset where
  size := P.size + Q.size
  le a b :=
    if ha : a.val < P.size then
      if hb : b.val < P.size then P.le ⟨a.val, ha⟩ ⟨b.val, hb⟩ else False
    else
      if hb : b.val < P.size then True
      else Q.le ⟨a.val - P.size, by omega⟩ ⟨b.val - P.size, by omega⟩
  refl a := by
    by_cases ha : a.val < P.size
    · simp only [dite_eq_left ha]; exact P.refl _
    · simp only [dite_eq_right ha]; exact Q.refl _
  antisymm a b h1 h2 := by
    by_cases ha : a.val < P.size <;> by_cases hb : b.val < P.size
    · simp only [dite_eq_left ha, dite_eq_left hb] at h1 h2
      exact Fin.ext (congrArg (@Fin.val P.size) (P.antisymm _ _ h1 h2))
    · simp only [dite_eq_left ha, dite_eq_right hb] at h1
    · simp only [dite_eq_right ha, dite_eq_left hb] at h2
    · simp only [dite_eq_right ha, dite_eq_right hb] at h1 h2
      have hv := congrArg (@Fin.val Q.size)
        (Q.antisymm ⟨a.val - P.size, by omega⟩ ⟨b.val - P.size, by omega⟩ h1 h2)
      dsimp only at hv
      exact Fin.ext (by omega)
  trans a b c h1 h2 := by
    by_cases ha : a.val < P.size <;> by_cases hb : b.val < P.size <;> by_cases hc : c.val < P.size
    · simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left hc] at h1 h2 ⊢
      exact P.trans _ _ _ h1 h2
    · simp only [dite_eq_left hb, dite_eq_right hc] at h2
    · simp only [dite_eq_left ha, dite_eq_right hb] at h1
    · simp only [dite_eq_left ha, dite_eq_right hb] at h1
    · simp only [dite_eq_right ha, dite_eq_left hc]
    · simp only [dite_eq_left hb, dite_eq_right hc] at h2
    · simp only [dite_eq_right ha, dite_eq_left hc]
    · simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_right hc] at h1 h2 ⊢
      exact Q.trans _ _ _ h1 h2

def posetOp (P : FinPoset) : FinPoset where
  size := P.size
  le a b := P.le b a
  refl := P.refl
  antisymm a b h1 h2 := P.antisymm a b h2 h1
  trans a b c h1 h2 := P.trans c b a h2 h1

theorem posetOp_antichain_iso (k : Nat) :
    IsPosetIso (posetOp (antichainPoset k)) (antichainPoset k) :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => ⟨Eq.symm, Eq.symm⟩⟩

theorem posetOp_sum_iso (P Q : FinPoset) :
    IsPosetIso (posetOp (posetSum P Q)) (posetSum (posetOp Q) (posetOp P)) := by
  let e : Fin (P.size + Q.size) → Fin (Q.size + P.size) := fun a =>
    if ha : a.val < P.size then ⟨Q.size + a.val, by omega⟩
    else ⟨a.val - P.size, by omega⟩
  let inv : Fin (Q.size + P.size) → Fin (P.size + Q.size) := fun b =>
    if hb : b.val < Q.size then ⟨P.size + b.val, by omega⟩
    else ⟨b.val - Q.size, by omega⟩
  refine ⟨e, inv, ?_, ?_, ?_⟩
  · intro a; dsimp only [e, inv]
    have ha_lt : a.val < P.size + Q.size := a.isLt
    by_cases ha : a.val < P.size
    · have h1 : ¬ (Q.size + a.val < Q.size) := by omega
      simp only [dite_eq_left ha, dite_eq_right h1]; exact Fin.ext (by dsimp only; omega)
    · have h1 : a.val - P.size < Q.size := by omega
      simp only [dite_eq_right ha, dite_eq_left h1]; exact Fin.ext (by dsimp only; omega)
  · intro b; dsimp only [e, inv]
    have hb_lt : b.val < Q.size + P.size := b.isLt
    by_cases hb : b.val < Q.size
    · have h1 : ¬ (P.size + b.val < P.size) := by omega
      simp only [dite_eq_left hb, dite_eq_right h1]; exact Fin.ext (by dsimp only; omega)
    · have h1 : b.val - Q.size < P.size := by omega
      simp only [dite_eq_right hb, dite_eq_left h1]; exact Fin.ext (by dsimp only; omega)
  · intro a b; dsimp only [posetOp, posetSum, e]
    have ha_lt : a.val < P.size + Q.size := a.isLt
    have hb_lt : b.val < P.size + Q.size := b.isLt
    by_cases ha : a.val < P.size <;> by_cases hb : b.val < P.size
    · have h1 : ¬ (Q.size + a.val < Q.size) := by omega
      have h2 : ¬ (Q.size + b.val < Q.size) := by omega
      simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_right h1, dite_eq_right h2]
      have ea : (⟨Q.size + a.val - Q.size, by omega⟩ : Fin P.size) = ⟨a.val, ha⟩ :=
        Fin.ext (by dsimp only; omega)
      have eb : (⟨Q.size + b.val - Q.size, by omega⟩ : Fin P.size) = ⟨b.val, hb⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [ea, eb]
    · have h1 : ¬ (Q.size + a.val < Q.size) := by omega
      have h2 : b.val - P.size < Q.size := by omega
      simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_right h1, dite_eq_left h2]
    · have h1 : a.val - P.size < Q.size := by omega
      have h2 : ¬ (Q.size + b.val < Q.size) := by omega
      simp only [dite_eq_right ha, dite_eq_left hb, dite_eq_left h1, dite_eq_right h2]
    · have h1 : a.val - P.size < Q.size := by omega
      have h2 : b.val - P.size < Q.size := by omega
      simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_left h1, dite_eq_left h2]

theorem posetSum_congr_left {P P' Q : FinPoset} (h : IsPosetIso P P') :
    IsPosetIso (posetSum P Q) (posetSum P' Q) := by
  obtain ⟨e, inv, hl, hr, hm⟩ := h
  let ef : Fin (P.size + Q.size) → Fin (P'.size + Q.size) := fun a =>
    if ha : a.val < P.size then ⟨(e ⟨a.val, ha⟩).val, by have := (e ⟨a.val, ha⟩).isLt; omega⟩
    else ⟨P'.size + (a.val - P.size), by omega⟩
  let invf : Fin (P'.size + Q.size) → Fin (P.size + Q.size) := fun b =>
    if hb : b.val < P'.size then ⟨(inv ⟨b.val, hb⟩).val, by have := (inv ⟨b.val, hb⟩).isLt; omega⟩
    else ⟨P.size + (b.val - P'.size), by omega⟩
  refine ⟨ef, invf, ?_, ?_, ?_⟩
  · intro a; dsimp only [ef, invf]
    by_cases ha : a.val < P.size
    · have h1 : (e ⟨a.val, ha⟩).val < P'.size := (e ⟨a.val, ha⟩).isLt
      simp only [dite_eq_left ha, dite_eq_left h1]
      have := congrArg Fin.val (hl ⟨a.val, ha⟩)
      exact Fin.ext this
    · have h1 : ¬ (P'.size + (a.val - P.size) < P'.size) := by omega
      simp only [dite_eq_right ha, dite_eq_right h1]
      exact Fin.ext (by dsimp only; omega)
  · intro b; dsimp only [ef, invf]
    by_cases hb : b.val < P'.size
    · have h1 : (inv ⟨b.val, hb⟩).val < P.size := (inv ⟨b.val, hb⟩).isLt
      simp only [dite_eq_left hb, dite_eq_left h1]
      have := congrArg Fin.val (hr ⟨b.val, hb⟩)
      exact Fin.ext this
    · have h1 : ¬ (P.size + (b.val - P'.size) < P.size) := by omega
      simp only [dite_eq_right hb, dite_eq_right h1]
      exact Fin.ext (by dsimp only; omega)
  · intro a b; dsimp only [posetSum, ef]
    by_cases ha : a.val < P.size <;> by_cases hb : b.val < P.size
    · have h1 : (e ⟨a.val, ha⟩).val < P'.size := (e ⟨a.val, ha⟩).isLt
      have h2 : (e ⟨b.val, hb⟩).val < P'.size := (e ⟨b.val, hb⟩).isLt
      simp only [dite_eq_left ha, dite_eq_left hb, dite_eq_left h1, dite_eq_left h2]
      exact hm ⟨a.val, ha⟩ ⟨b.val, hb⟩
    · have h1 : (e ⟨a.val, ha⟩).val < P'.size := (e ⟨a.val, ha⟩).isLt
      have h2 : ¬ (P'.size + (b.val - P.size) < P'.size) := by omega
      simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_left h1, dite_eq_right h2]
    · have h1 : ¬ (P'.size + (a.val - P.size) < P'.size) := by omega
      have h2 : (e ⟨b.val, hb⟩).val < P'.size := (e ⟨b.val, hb⟩).isLt
      simp only [dite_eq_right ha, dite_eq_left hb, dite_eq_right h1, dite_eq_left h2]
    · have h1 : ¬ (P'.size + (a.val - P.size) < P'.size) := by omega
      have h2 : ¬ (P'.size + (b.val - P.size) < P'.size) := by omega
      have ha_lt : a.val < P.size + Q.size := a.isLt
      have hb_lt : b.val < P.size + Q.size := b.isLt
      simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_right h1, dite_eq_right h2]
      have ea : (⟨P'.size + (a.val - P.size) - P'.size, by omega⟩ : Fin Q.size) =
          ⟨a.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      have eb : (⟨P'.size + (b.val - P.size) - P'.size, by omega⟩ : Fin Q.size) =
          ⟨b.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ea, eb]

theorem posetSum_congr_right {P Q Q' : FinPoset} (h : IsPosetIso Q Q') :
    IsPosetIso (posetSum P Q) (posetSum P Q') := by
  obtain ⟨e, inv, hl, hr, hm⟩ := h
  let ef : Fin (P.size + Q.size) → Fin (P.size + Q'.size) := fun a =>
    if ha : a.val < P.size then ⟨a.val, by omega⟩
    else ⟨P.size + (e ⟨a.val - P.size, by omega⟩).val,
      by have := (e ⟨a.val - P.size, by omega⟩).isLt; omega⟩
  let invf : Fin (P.size + Q'.size) → Fin (P.size + Q.size) := fun b =>
    if hb : b.val < P.size then ⟨b.val, by omega⟩
    else ⟨P.size + (inv ⟨b.val - P.size, by omega⟩).val,
      by have := (inv ⟨b.val - P.size, by omega⟩).isLt; omega⟩
  refine ⟨ef, invf, ?_, ?_, ?_⟩
  · intro a; dsimp only [ef, invf]
    have ha_lt : a.val < P.size + Q.size := a.isLt
    by_cases ha : a.val < P.size
    · simp only [dite_eq_left ha]
      exact Fin.ext rfl
    · have h1 : ¬ (P.size + (e ⟨a.val - P.size, by omega⟩).val < P.size) := by omega
      simp only [dite_eq_right ha, dite_eq_right h1]
      apply Fin.ext; dsimp only
      have hv := congrArg Fin.val (hl ⟨a.val - P.size, by omega⟩)
      have harg : (⟨P.size + (e ⟨a.val - P.size, by omega⟩).val - P.size, by
          have := (e ⟨a.val - P.size, by omega⟩).isLt; omega⟩ : Fin Q'.size) =
          e ⟨a.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [harg]
      dsimp only at hv; omega
  · intro b; dsimp only [ef, invf]
    have hb_lt : b.val < P.size + Q'.size := b.isLt
    by_cases hb : b.val < P.size
    · simp only [dite_eq_left hb]
      exact Fin.ext rfl
    · have h1 : ¬ (P.size + (inv ⟨b.val - P.size, by omega⟩).val < P.size) := by omega
      simp only [dite_eq_right hb, dite_eq_right h1]
      apply Fin.ext; dsimp only
      have hv := congrArg Fin.val (hr ⟨b.val - P.size, by omega⟩)
      have harg : (⟨P.size + (inv ⟨b.val - P.size, by omega⟩).val - P.size, by
          have := (inv ⟨b.val - P.size, by omega⟩).isLt; omega⟩ : Fin Q.size) =
          inv ⟨b.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [harg]
      dsimp only at hv; omega
  · intro a b; dsimp only [posetSum, ef]
    have ha_lt : a.val < P.size + Q.size := a.isLt
    have hb_lt : b.val < P.size + Q.size := b.isLt
    by_cases ha : a.val < P.size <;> by_cases hb : b.val < P.size
    · simp only [dite_eq_left ha, dite_eq_left hb]
    · have h2 : ¬ (P.size + (e ⟨b.val - P.size, by omega⟩).val < P.size) := by omega
      simp only [dite_eq_left ha, dite_eq_right hb, dite_eq_right h2]
    · have h1 : ¬ (P.size + (e ⟨a.val - P.size, by omega⟩).val < P.size) := by omega
      simp only [dite_eq_right ha, dite_eq_left hb, dite_eq_right h1]
    · have h1 : ¬ (P.size + (e ⟨a.val - P.size, by omega⟩).val < P.size) := by omega
      have h2 : ¬ (P.size + (e ⟨b.val - P.size, by omega⟩).val < P.size) := by omega
      simp only [dite_eq_right ha, dite_eq_right hb, dite_eq_right h1, dite_eq_right h2]
      have ea : (⟨P.size + (e ⟨a.val - P.size, by omega⟩).val - P.size, by omega⟩ : Fin Q'.size) =
          e ⟨a.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      have eb : (⟨P.size + (e ⟨b.val - P.size, by omega⟩).val - P.size, by omega⟩ : Fin Q'.size) =
          e ⟨b.val - P.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ea, eb]
      exact hm ⟨a.val - P.size, by omega⟩ ⟨b.val - P.size, by omega⟩

theorem posetSum_empty_right_iso (P : FinPoset) :
    IsPosetIso (posetSum P emptyPoset) P := by
  refine ⟨fun a => ⟨a.val, by have := a.isLt; dsimp [posetSum, emptyPoset] at this ⊢; omega⟩,
          fun b => ⟨b.val, by dsimp [posetSum, emptyPoset]; omega⟩,
          fun _ => Fin.ext rfl, fun _ => Fin.ext rfl, fun a b => ?_⟩
  have ha : a.val < P.size := by have := a.isLt; dsimp [posetSum, emptyPoset] at this; omega
  have hb : b.val < P.size := by have := b.isLt; dsimp [posetSum, emptyPoset] at this; omega
  dsimp only [posetSum]
  simp only [dite_eq_left ha, dite_eq_left hb]

theorem posetSum_assoc_iso (P Q R : FinPoset) :
    IsPosetIso (posetSum (posetSum P Q) R) (posetSum P (posetSum Q R)) := by
  let e : Fin (posetSum (posetSum P Q) R).size → Fin (posetSum P (posetSum Q R)).size :=
    fun a => ⟨a.val, by dsimp [posetSum] at a ⊢; omega⟩
  let inv : Fin (posetSum P (posetSum Q R)).size → Fin (posetSum (posetSum P Q) R).size :=
    fun b => ⟨b.val, by dsimp [posetSum] at b ⊢; omega⟩
  refine ⟨e, inv, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl, fun a b => ?_⟩
  dsimp only [posetSum, e]
  by_cases haP : a.val < P.size <;> by_cases hbP : b.val < P.size
  · have haPQ : a.val < P.size + Q.size := by omega
    have hbPQ : b.val < P.size + Q.size := by omega
    simp only [dite_eq_left haPQ, dite_eq_left hbPQ, dite_eq_left haP, dite_eq_left hbP]
  · have haPQ : a.val < P.size + Q.size := by omega
    by_cases hbPQ : b.val < P.size + Q.size
    · simp only [dite_eq_left haPQ, dite_eq_left hbPQ, dite_eq_left haP, dite_eq_right hbP]
    · simp only [dite_eq_left haPQ, dite_eq_right hbPQ, dite_eq_left haP, dite_eq_right hbP]
  · have hbPQ : b.val < P.size + Q.size := by omega
    by_cases haPQ : a.val < P.size + Q.size
    · simp only [dite_eq_left haPQ, dite_eq_left hbPQ, dite_eq_right haP, dite_eq_left hbP]
    · simp only [dite_eq_right haPQ, dite_eq_left hbPQ, dite_eq_right haP, dite_eq_left hbP]
  · by_cases haPQ : a.val < P.size + Q.size <;> by_cases hbPQ : b.val < P.size + Q.size
    · have h1 : a.val - P.size < Q.size := by omega
      have h2 : b.val - P.size < Q.size := by omega
      simp only [dite_eq_left haPQ, dite_eq_left hbPQ, dite_eq_right haP, dite_eq_right hbP,
        dite_eq_left h1, dite_eq_left h2]
    · have h1 : a.val - P.size < Q.size := by omega
      have h2 : ¬ (b.val - P.size < Q.size) := by omega
      simp only [dite_eq_left haPQ, dite_eq_right hbPQ, dite_eq_right haP, dite_eq_right hbP,
        dite_eq_left h1, dite_eq_right h2]
    · have h1 : ¬ (a.val - P.size < Q.size) := by omega
      have h2 : b.val - P.size < Q.size := by omega
      simp only [dite_eq_right haPQ, dite_eq_left hbPQ, dite_eq_right haP, dite_eq_right hbP,
        dite_eq_right h1, dite_eq_left h2]
    · have h1 : ¬ (a.val - P.size < Q.size) := by omega
      have h2 : ¬ (b.val - P.size < Q.size) := by omega
      have ha' : a.val < (P.size + Q.size) + R.size := a.isLt
      have hb' : b.val < (P.size + Q.size) + R.size := b.isLt
      simp only [dite_eq_right haPQ, dite_eq_right hbPQ, dite_eq_right haP, dite_eq_right hbP,
        dite_eq_right h1, dite_eq_right h2]
      have ea : (⟨a.val - (P.size + Q.size), by omega⟩ : Fin R.size) =
          ⟨a.val - P.size - Q.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      have eb : (⟨b.val - (P.size + Q.size), by omega⟩ : Fin R.size) =
          ⟨b.val - P.size - Q.size, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ea, eb]

def HasGridCopy {t n : Nat} (P : FinPoset) (F : List (GridN t n))
    (f : Fin P.size → GridN t n) : Prop :=
  (∀ a, f a ∈ F) ∧ ∀ a b, P.le a b ↔ gLe (f a) (f b)

def HasGridInducedCopy {t n : Nat} (P : FinPoset) (F : List (GridN t n)) : Prop :=
  ∃ f : Fin P.size → GridN t n, HasGridCopy P F f

def GridPosetSat {t n : Nat} (P : FinPoset) (F : List (GridN t n)) : Prop :=
  F.Nodup ∧ ¬ HasGridInducedCopy P F ∧
    ∀ X : GridN t n, X ∉ F → HasGridInducedCopy P (X :: F)

theorem hasGridInducedCopy_of_iso {t n : Nat} {P Q : FinPoset} (hiso : IsPosetIso P Q)
    {F : List (GridN t n)} (h : HasGridInducedCopy P F) : HasGridInducedCopy Q F := by
  obtain ⟨e, inv, _, hr, hm⟩ := hiso
  obtain ⟨f, hmem, hord⟩ := h
  exact ⟨fun b => f (inv b), fun b => hmem (inv b),
    fun b1 b2 => by
      have h := hm (inv b1) (inv b2)
      rw [hr b1, hr b2] at h
      exact h.symm.trans (hord (inv b1) (inv b2))⟩

theorem gridPosetSat_of_iso {t n : Nat} {P Q : FinPoset} (hiso : IsPosetIso P Q)
    {F : List (GridN t n)} (hsat : GridPosetSat P F) : GridPosetSat Q F :=
  ⟨hsat.1,
   fun hc => hsat.2.1 (hasGridInducedCopy_of_iso (isPosetIso_symm hiso) hc),
   fun X hX => hasGridInducedCopy_of_iso hiso (hsat.2.2 X hX)⟩

theorem hasGridInducedCopy_rev_iff {t n : Nat} {P : FinPoset} {F : List (GridN t n)} :
    HasGridInducedCopy (posetOp P) (F.map gRev) ↔ HasGridInducedCopy P F := by
  constructor
  · intro ⟨f, hmem, hord⟩
    refine ⟨fun a => gRev (f a), fun a => ?_, fun a b => ?_⟩
    · dsimp only
      obtain ⟨Y, hY, heq⟩ := List.mem_map.mp (hmem a)
      rw [← heq, gRev_invol]; exact hY
    · exact (hord b a).trans gLe_gRev_iff.symm
  · intro ⟨f, hmem, hord⟩
    exact ⟨fun a => gRev (f a), fun a => List.mem_map.mpr ⟨f a, hmem a, rfl⟩,
      fun a b => (hord b a).trans gLe_gRev_iff.symm⟩

theorem gridPosetSat_rev {t n : Nat} {P : FinPoset} {F : List (GridN t n)}
    (hsat : GridPosetSat P F) : GridPosetSat (posetOp P) (F.map gRev) := by
  refine ⟨nodup_map_inj (fun _ _ h => gRev_inj h) hsat.1,
          fun hc => hsat.2.1 (hasGridInducedCopy_rev_iff.mp hc),
          fun X hX => ?_⟩
  have hmem : gRev X ∉ F := fun hm =>
    hX (List.mem_map.mpr ⟨gRev X, hm, gRev_invol X⟩)
  have hc := hasGridInducedCopy_rev_iff.mpr (hsat.2.2 (gRev X) hmem)
  rwa [List.map_cons, gRev_invol] at hc

theorem hasGridInducedCopy_AkP_iff {t n k : Nat} {P : FinPoset} {F : List (GridN t n)} :
    HasGridInducedCopy (posetSum (antichainPoset k) P) F ↔
    ∃ (g : Fin k → GridN t n) (f : Fin P.size → GridN t n),
      (∀ r, g r ∈ F) ∧
      (∀ r1 r2, gLe (g r1) (g r2) ↔ r1 = r2) ∧
      HasGridCopy P F f ∧
      (∀ r b, gLt (f b) (g r)) := by
  constructor
  · intro ⟨h, hmem, hord⟩
    let g : Fin k → GridN t n := fun r => h ⟨r.val, by dsimp [posetSum, antichainPoset]; omega⟩
    let f : Fin P.size → GridN t n := fun b =>
      h ⟨k + b.val, by dsimp [posetSum, antichainPoset]; omega⟩
    refine ⟨g, f, fun r => hmem _, ?_, ⟨fun b => hmem _, ?_⟩, ?_⟩
    · intro r1 r2
      have h1 : r1.val < k := r1.isLt
      have h2 : r2.val < k := r2.isLt
      have ho := hord ⟨r1.val, by dsimp [posetSum, antichainPoset]; omega⟩
                      ⟨r2.val, by dsimp [posetSum, antichainPoset]; omega⟩
      dsimp only [posetSum, antichainPoset] at ho
      simp only [dite_eq_left h1, dite_eq_left h2] at ho
      exact ho.symm
    · intro b1 b2
      have h1 : ¬ (k + b1.val < k) := by omega
      have h2 : ¬ (k + b2.val < k) := by omega
      have ho := hord ⟨k + b1.val, by dsimp [posetSum, antichainPoset]; omega⟩
                      ⟨k + b2.val, by dsimp [posetSum, antichainPoset]; omega⟩
      dsimp only [posetSum, antichainPoset] at ho
      simp only [dite_eq_right h1, dite_eq_right h2] at ho
      have eb1 : (⟨k + b1.val - k, by omega⟩ : Fin P.size) = b1 := Fin.ext (by dsimp only; omega)
      have eb2 : (⟨k + b2.val - k, by omega⟩ : Fin P.size) = b2 := Fin.ext (by dsimp only; omega)
      rw [eb1, eb2] at ho; exact ho
    · intro r b
      have hr : r.val < k := r.isLt
      have hb : ¬ (k + b.val < k) := by omega
      have ho1 := hord ⟨k + b.val, by dsimp [posetSum, antichainPoset]; omega⟩
                       ⟨r.val, by dsimp [posetSum, antichainPoset]; omega⟩
      have ho2 := hord ⟨r.val, by dsimp [posetSum, antichainPoset]; omega⟩
                       ⟨k + b.val, by dsimp [posetSum, antichainPoset]; omega⟩
      dsimp only [posetSum, antichainPoset] at ho1 ho2
      simp only [dite_eq_right hb, dite_eq_left hr] at ho1 ho2
      exact ⟨ho1.mp trivial, fun heq => ho2.mpr (by
        have h' : gLe (g r) (f b) := by rw [heq]; exact gLe_refl _
        exact h')⟩
  · intro ⟨g, f, hgF, hgA, ⟨hfF, hfO⟩, hlt⟩
    let h : Fin (posetSum (antichainPoset k) P).size → GridN t n := fun a =>
      if ha : a.val < k then g ⟨a.val, ha⟩
      else f ⟨a.val - k, by have := a.isLt; dsimp [posetSum, antichainPoset] at this; omega⟩
    refine ⟨h, fun a => ?_, fun a b => ?_⟩
    · dsimp only [h]
      by_cases ha : a.val < k
      · simp only [dite_eq_left ha]; exact hgF _
      · simp only [dite_eq_right ha]; exact hfF _
    · dsimp only [posetSum, antichainPoset, h]
      have ha_lt : a.val < k + P.size := a.isLt
      have hb_lt : b.val < k + P.size := b.isLt
      by_cases ha : a.val < k <;> by_cases hb : b.val < k
      · simp only [dite_eq_left ha, dite_eq_left hb]
        exact (hgA ⟨a.val, ha⟩ ⟨b.val, hb⟩).symm
      · simp only [dite_eq_left ha, dite_eq_right hb]
        constructor
        · intro hf'; exact False.elim hf'
        · intro hle
          exact False.elim ((hlt ⟨a.val, ha⟩ ⟨b.val - k, by omega⟩).2 (gLe_antisymm (hlt _ _).1 hle))
      · simp only [dite_eq_right ha, dite_eq_left hb]
        exact ⟨fun _ => (hlt ⟨b.val, hb⟩ ⟨a.val - k, by omega⟩).1, fun _ => trivial⟩
      · simp only [dite_eq_right ha, dite_eq_right hb]
        exact hfO ⟨a.val - k, by omega⟩ ⟨b.val - k, by omega⟩

-- ============================================================================
-- Section 3: Hypergrid Slice-Partition Lower Bound
-- ============================================================================

theorem grid_straddle_lb {t n : Nat} :
    ∀ (m : Nat) (F : List (GridN t n)) (L : List (Fin n × Nat)),
      L.length ≤ m →
      F.Nodup →
      F ≠ [] →
      L.Nodup →
      (∀ p ∈ L, 1 ≤ p.2 ∧ p.2 < t ∧
        ∃ X ∈ F, ∃ Y ∈ F,
          (X p.1).val = p.2 - 1 ∧ p.2 ≤ (Y p.1).val ∧
          ∀ j : Fin n, j ≠ p.1 → X j = Y j) →
      L.length + 1 ≤ F.length
  | 0, F, L, hm, _, hFne, _, _ => by
    cases L with
    | nil =>
      cases F with
      | nil => exact absurd rfl hFne
      | cons _ _ => simp
    | cons _ _ => simp at hm
  | m' + 1, F, L, hm, hFnd, hFne, hLnd, hLw => by
    classical
    cases hLeq : L with
    | nil =>
      cases F with
      | nil => exact absurd rfl hFne
      | cons _ _ => simp
    | cons p0 rest =>
      rw [hLeq] at hm hLnd hLw
      let i : Fin n := p0.1
      let same : List (Fin n × Nat) := L.filter (fun p => decide (p.1 = i))
      let diff : List (Fin n × Nat) := L.filter (fun p => decide (p.1 ≠ i))
      have hpart : same.length + diff.length = L.length := by
        have h := length_filter_add_not (fun p : Fin n × Nat => decide (p.1 = i)) L
        have hneg : (L.filter (fun p => !decide (p.1 = i))) = diff := by
          dsimp [diff]; apply List.filter_congr; intro p _
          by_cases hp : p.1 = i <;> simp [hp]
        rw [hneg] at h; exact h
      have hp0_same : p0 ∈ same :=
        List.mem_filter.mpr ⟨by rw [hLeq]; exact List.mem_cons_self .., decide_eq_true rfl⟩
      have hsame_ne : same ≠ [] := fun he => by rw [he] at hp0_same; cases hp0_same
      have hsame_pos : 1 ≤ same.length := by
        cases h : same with
        | nil => exact absurd h hsame_ne
        | cons _ _ => simp
      have hdiff_le : diff.length ≤ m' := by
        rw [hLeq] at hpart; simp only [List.length_cons] at hpart hm; omega
      have hsame_nd : same.Nodup := nodup_filter_ok _ (hLeq ▸ hLnd)
      have hdiff_nd : diff.Nodup := nodup_filter_ok _ (hLeq ▸ hLnd)
      -- Max threshold in same gives a witness Y* with (Y* i).val >= cmax > all p.2 - 1
      obtain ⟨pmax, hpmax_s, hpmax_ge⟩ := exists_max_in_list Prod.snd hsame_ne
      have hpmax_L : pmax ∈ p0 :: rest := hLeq ▸ (List.mem_filter.mp hpmax_s).1
      have hpmax_i : pmax.1 = i := of_decide_eq_true (List.mem_filter.mp hpmax_s).2
      obtain ⟨_, hpmax_lt, _, _, Ymax, hYmaxF, _, hYmax_ge, _⟩ := hLw pmax hpmax_L
      let vstar : Nat := (Ymax i).val
      have hvstar_lt : vstar < t := (Ymax i).isLt
      have hvstar_ge : pmax.2 ≤ vstar := by dsimp [vstar]; rw [← hpmax_i]; exact hYmax_ge
      let baseVals : List Nat := same.map (fun p => p.2 - 1)
      have hbase_nd : baseVals.Nodup := nodup_map_on (fun a ha b hb heq => by
        have ha1 : a.1 = i := of_decide_eq_true (List.mem_filter.mp ha).2
        have hb1 : b.1 = i := of_decide_eq_true (List.mem_filter.mp hb).2
        have ha2 : 1 ≤ a.2 := (hLw a (hLeq ▸ (List.mem_filter.mp ha).1)).1
        have hb2 : 1 ≤ b.2 := (hLw b (hLeq ▸ (List.mem_filter.mp hb).1)).1
        exact Prod.ext (ha1.trans hb1.symm) (by omega)) hsame_nd
      have hvstar_not : vstar ∉ baseVals := fun hm' => by
        obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm'
        have hle := hpmax_ge a ha
        have h1 : 1 ≤ a.2 := (hLw a (hLeq ▸ (List.mem_filter.mp ha).1)).1
        omega
      let Fv : Nat → List (GridN t n) := fun v => F.filter (fun Z => decide ((Z i).val = v))
      let vals : List Nat := (List.range t).filter (fun v => decide (Fv v ≠ []))
      have hvals_nd : vals.Nodup := nodup_filter_ok _ List.nodup_range
      have hvals_ge : same.length + 1 ≤ vals.length := by
        have hsub : ∀ v ∈ vstar :: baseVals, v ∈ vals := fun v hv => by
          refine List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hvb
            · exact List.mem_range.mpr hvstar_lt
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hvb
              have ⟨h1, h2, _⟩ := hLw a (hLeq ▸ (List.mem_filter.mp ha).1)
              exact List.mem_range.mpr (by omega)
          · rcases List.mem_cons.mp hv with rfl | hvb
            · intro he
              have hm' : Ymax ∈ Fv vstar := List.mem_filter.mpr ⟨hYmaxF, decide_eq_true rfl⟩
              rw [he] at hm'; cases hm'
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hvb
              have ha_i : a.1 = i := of_decide_eq_true (List.mem_filter.mp ha).2
              obtain ⟨_, _, Xa, hXaF, _, _, hXa_eq, _, _⟩ := hLw a (hLeq ▸ (List.mem_filter.mp ha).1)
              intro he
              have hm' : Xa ∈ Fv (a.2 - 1) :=
                List.mem_filter.mpr ⟨hXaF, decide_eq_true (by rw [← ha_i]; exact hXa_eq)⟩
              rw [he] at hm'; cases hm'
        have hle := length_le_of_subset_nodup (List.nodup_cons.mpr ⟨hvstar_not, hbase_nd⟩) hsub
        simpa [baseVals] using hle
      let Lv : Nat → List (Fin n × Nat) := fun v =>
        diff.filter (fun p => decide (∃ X ∈ Fv v, ∃ Y ∈ Fv v,
          (X p.1).val = p.2 - 1 ∧ p.2 ≤ (Y p.1).val ∧ ∀ j : Fin n, j ≠ p.1 → X j = Y j))
      have hdiff_cov : diff.length ≤ (vals.map (fun v => (Lv v).length)).sum :=
        length_le_sum_flatMap hdiff_nd (fun p hp => by
          have hp_ne : p.1 ≠ i := of_decide_eq_true (List.mem_filter.mp hp).2
          have hp_L : p ∈ p0 :: rest := hLeq ▸ (List.mem_filter.mp hp).1
          obtain ⟨_, _, X, hXF, Y, hYF, hXeq, hYge, hoth⟩ := hLw p hp_L
          have hXiYi : X i = Y i := hoth i (Ne.symm hp_ne)
          let v : Nat := (X i).val
          have hXv : X ∈ Fv v := List.mem_filter.mpr ⟨hXF, decide_eq_true rfl⟩
          have hYv : Y ∈ Fv v := List.mem_filter.mpr ⟨hYF, decide_eq_true (by
            dsimp [v]; rw [hXiYi])⟩
          refine ⟨v, ?_, ?_⟩
          · refine List.mem_filter.mpr ⟨List.mem_range.mpr (X i).isLt, decide_eq_true ?_⟩
            intro he; rw [he] at hXv; cases hXv
          · exact List.mem_filter.mpr ⟨hp, decide_eq_true ⟨X, hXv, Y, hYv, hXeq, hYge, hoth⟩⟩)
      have hih_all : ∀ v ∈ vals, (Lv v).length + 1 ≤ (Fv v).length := fun v hv => by
        have hFv_ne : Fv v ≠ [] := of_decide_eq_true (List.mem_filter.mp hv).2
        have hLv_len : (Lv v).length ≤ m' :=
          Nat.le_trans (length_le_of_subset_nodup (nodup_filter_ok _ hdiff_nd)
            (fun x hx => (List.mem_filter.mp hx).1)) hdiff_le
        refine grid_straddle_lb m' (Fv v) (Lv v) hLv_len (nodup_filter_ok _ hFnd) hFv_ne
          (nodup_filter_ok _ hdiff_nd) (fun p hp => ?_)
        have hp_d : p ∈ diff := (List.mem_filter.mp hp).1
        have hp_L : p ∈ p0 :: rest := hLeq ▸ (List.mem_filter.mp hp_d).1
        have ⟨h1, h2, _⟩ := hLw p hp_L
        exact ⟨h1, h2, of_decide_eq_true (List.mem_filter.mp hp).2⟩
      have hsum1 : (vals.map (fun v => (Lv v).length)).sum + vals.length ≤
          (vals.map (fun v => (Fv v).length)).sum := by
        have := sum_le_of_le hih_all
        rwa [sum_add_const] at this
      have hsum2 : (vals.map (fun v => (Fv v).length)).sum ≤ F.length :=
        sum_disjoint_sub_length hvals_nd
          (fun v _ => nodup_filter_ok _ hFnd)
          (fun v _ Z hZ => (List.mem_filter.mp hZ).1)
          (fun v1 _ v2 _ hne Z h1 h2 => hne (by
            have e1 : (Z i).val = v1 := of_decide_eq_true (List.mem_filter.mp h1).2
            have e2 : (Z i).val = v2 := of_decide_eq_true (List.mem_filter.mp h2).2
            exact e1.symm.trans e2))
      rw [← hLeq] at *
      omega

-- ============================================================================
-- Section 4: Main Theorems - sat*([t]^n, A_k * P) >= (t - 1) * n + 1
--            and sat*([t]^n, P * A_k) >= (t - 1) * n + 1
-- ============================================================================

theorem top_mem_AkP_sat {t n k : Nat} (ht : 1 ≤ t) (hk : 2 ≤ k) (P : FinPoset)
    {F : List (GridN t n)} (hsat : GridPosetSat (posetSum (antichainPoset k) P) F) :
    gTop t n ht ∈ F := by
  by_cases hm : gTop t n ht ∈ F
  · exact hm
  · exfalso
    obtain ⟨g, f, hgCF, hgA, hf, hlt⟩ :=
      hasGridInducedCopy_AkP_iff.mp (hsat.2.2 (gTop t n ht) hm)
    have hnot_g : ∀ r : Fin k, g r ≠ gTop t n ht := fun r hr => by
      let s : Fin k := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hsr : s ≠ r := fun e => by
        dsimp [s] at e
        by_cases h0 : r.val = 0
        · rw [ite_eq_left h0] at e; have hv : (1 : Nat) = r.val := congrArg Fin.val e; omega
        · rw [ite_eq_right h0] at e; have hv : (0 : Nat) = r.val := congrArg Fin.val e; exact h0 hv.symm
      exact hsr ((hgA s r).mp (hr ▸ gLe_top ht (g s)))
    have hnot_f : ∀ b : Fin P.size, f b ≠ gTop t n ht := fun b hb =>
      (hlt ⟨0, by omega⟩ b).2 (gLe_antisymm (hlt ⟨0, by omega⟩ b).1 (hb ▸ gLe_top ht _))
    exact hsat.2.1 (hasGridInducedCopy_AkP_iff.mpr
      ⟨g, f,
       fun r => (List.mem_cons.mp (hgCF r)).resolve_left (hnot_g r),
       hgA,
       ⟨fun b => (List.mem_cons.mp (hf.1 b)).resolve_left (hnot_f b), hf.2⟩,
       hlt⟩)

-- Structural theorem: for every coordinate i and every threshold c in {1, ..., t - 1},
-- F contains X, Y with X_i = c - 1, Y_i >= c, and X_j = Y_j for all j != i.
theorem has_straddle_pair_AkP {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (P : FinPoset)
    {F : List (GridN t n)} (hsat : GridPosetSat (posetSum (antichainPoset k) P) F)
    (i : Fin n) (c : Nat) (hc1 : 1 ≤ c) (hct : c < t) :
    ∃ X ∈ F, ∃ Y ∈ F,
      (X i).val = c - 1 ∧ c ≤ (Y i).val ∧ ∀ j : Fin n, j ≠ i → X j = Y j := by
  by_cases hp : ∃ X ∈ F, ∃ Y ∈ F,
      (X i).val = c - 1 ∧ c ≤ (Y i).val ∧ ∀ j : Fin n, j ≠ i → X j = Y j
  · exact hp
  · exfalso
    let cm1 : Fin t := ⟨c - 1, by omega⟩
    let drop : GridN t n → GridN t n := fun Z => gSet Z i cm1
    have hno_drop : ∀ Y ∈ F, c ≤ (Y i).val → drop Y ∉ F := fun Y hYF hYi hD =>
      hp ⟨drop Y, hD, Y, hYF, by dsimp [drop, cm1]; rw [gSet_self], hYi,
          fun j hji => by dsimp [drop]; rw [gSet_ne Y cm1 hji]⟩
    have htopF : gTop t n (by omega) ∈ F := top_mem_AkP_sat (by omega) hk P hsat
    let Q : GridN t n → Prop := fun Z =>
      Z ∈ F ∧ c ≤ (Z i).val ∧
      ∃ f : Fin P.size → GridN t n, HasGridCopy P F f ∧ ∀ b : Fin P.size, gLt (f b) (drop Z)
    -- Step 1: top satisfies Q
    have hQtop : Q (gTop t n (by omega)) := by
      have htop_i : c ≤ (gTop t n (by omega) i).val := by dsimp [gTop]; omega
      have hD_not : drop (gTop t n (by omega)) ∉ F := hno_drop _ htopF htop_i
      obtain ⟨g, f, hgCF, hgA, hf, hlt⟩ :=
        hasGridInducedCopy_AkP_iff.mp (hsat.2.2 (drop (gTop t n (by omega))) hD_not)
      have hnot_f : ∀ b : Fin P.size, f b ≠ drop (gTop t n (by omega)) := fun b hb => by
        have hcomp : ∀ r : Fin k, ∀ j : Fin n, j ≠ i → (g r j).val = t - 1 := fun r j hji => by
          have h1 := (hlt r b).1 j
          rw [hb] at h1; dsimp [drop] at h1
          rw [gSet_ne _ cm1 hji] at h1
          dsimp [gTop] at h1
          have h2 := (g r j).isLt; omega
        by_cases h01 : (g ⟨0, by omega⟩ i).val ≤ (g ⟨1, by omega⟩ i).val
        · have hle : gLe (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) := fun j => by
            by_cases hji : j = i
            · rw [hji]; exact h01
            · rw [hcomp ⟨0, by omega⟩ j hji, hcomp ⟨1, by omega⟩ j hji]; exact Nat.le_refl _
          have heq := (hgA ⟨0, by omega⟩ ⟨1, by omega⟩).mp hle
          have hv : (0 : Nat) = 1 := congrArg Fin.val heq; omega
        · have hle : gLe (g ⟨1, by omega⟩) (g ⟨0, by omega⟩) := fun j => by
            by_cases hji : j = i
            · rw [hji]; omega
            · rw [hcomp ⟨1, by omega⟩ j hji, hcomp ⟨0, by omega⟩ j hji]; exact Nat.le_refl _
          have heq := (hgA ⟨1, by omega⟩ ⟨0, by omega⟩).mp hle
          have hv : (1 : Nat) = 0 := congrArg Fin.val heq; omega
      have hfF : ∀ b : Fin P.size, f b ∈ F := fun b =>
        (List.mem_cons.mp (hf.1 b)).resolve_left (hnot_f b)
      have hex_g : ∃ r0 : Fin k, g r0 = drop (gTop t n (by omega)) := by
        by_cases he : ∃ r0 : Fin k, g r0 = drop (gTop t n (by omega))
        · exact he
        · exfalso
          exact hsat.2.1 (hasGridInducedCopy_AkP_iff.mpr
            ⟨g, f,
             fun r => (List.mem_cons.mp (hgCF r)).resolve_left (fun eq => he ⟨r, eq⟩),
             hgA, ⟨hfF, hf.2⟩, hlt⟩)
      obtain ⟨r0, hr0⟩ := hex_g
      exact ⟨htopF, htop_i, f, ⟨hfF, hf.2⟩, fun b => hr0 ▸ hlt r0 b⟩
    -- Step 2: Take Y in Q of minimum coordinate sum
    obtain ⟨Y, ⟨hYF, hYi, f, hf, hf_lt⟩, hYmin⟩ := exists_min_nat Q gSum hQtop
    have hD_not : drop Y ∉ F := hno_drop Y hYF hYi
    obtain ⟨g', f', hg'CF, hg'A, hf', hlt'⟩ :=
      hasGridInducedCopy_AkP_iff.mp (hsat.2.2 (drop Y) hD_not)
    -- Case 1: drop Y appears in f' -> combine f with g' inside F
    by_cases hinf : ∃ b0 : Fin P.size, f' b0 = drop Y
    · obtain ⟨b0, hb0⟩ := hinf
      have hg'F : ∀ r : Fin k, g' r ∈ F := fun r =>
        (List.mem_cons.mp (hg'CF r)).resolve_left (fun eq => (hlt' r b0).2 (hb0.trans eq.symm))
      exact hsat.2.1 (hasGridInducedCopy_AkP_iff.mpr
        ⟨g', f, hg'F, hg'A, hf, fun r b => gLt_trans (hf_lt b) (hb0 ▸ hlt' r b0)⟩)
    -- Case 2: drop Y appears in g' at some r0
    · have hf'F : ∀ b : Fin P.size, f' b ∈ F := fun b =>
        (List.mem_cons.mp (hf'.1 b)).resolve_left (fun eq => hinf ⟨b, eq⟩)
      have hex_g' : ∃ r0 : Fin k, g' r0 = drop Y := by
        by_cases he : ∃ r0 : Fin k, g' r0 = drop Y
        · exact he
        · exfalso
          exact hsat.2.1 (hasGridInducedCopy_AkP_iff.mpr
            ⟨g', f',
             fun r => (List.mem_cons.mp (hg'CF r)).resolve_left (fun eq => he ⟨r, eq⟩),
             hg'A, ⟨hf'F, hf'.2⟩, hlt'⟩)
      obtain ⟨r0, hr0⟩ := hex_g'
      have hDY_lt_Y : gLt (drop Y) Y := gLt_gSet_of_lt (by dsimp [cm1]; omega)
      -- If no g' r (r != r0) is comparable to Y, replace g' r0 by Y!
      by_cases hcmp : ∃ r : Fin k, r ≠ r0 ∧ (gLe (g' r) Y ∨ gLe Y (g' r))
      · obtain ⟨r, hrne, hrel⟩ := hcmp
        have hgrF : g' r ∈ F :=
          (List.mem_cons.mp (hg'CF r)).resolve_left (fun eq =>
            hrne ((hg'A r r0).mp (by rw [eq, hr0]; exact gLe_refl _)))
        rcases hrel with hsub | hsup
        · -- Subcase 2a: g' r < Y -> Q(g' r) with strictly smaller gSum!
          have hgr_lt_Y : gLt (g' r) Y :=
            ⟨hsub, fun eq => (hg'A r0 r).mp (by rw [hr0, eq]; exact hDY_lt_Y.1) |> fun e => hrne e.symm⟩
          have hgr_i : c ≤ (g' r i).val := by
            by_cases hle : (g' r i).val ≤ c - 1
            · exfalso
              have hleD : gLe (g' r) (drop Y) := fun j => by
                by_cases hji : j = i
                · rw [hji]; dsimp [drop, cm1]; rw [gSet_self]; exact hle
                · dsimp [drop]; rw [gSet_ne Y cm1 hji]; exact hsub j
              exact hrne ((hg'A r r0).mp (hr0 ▸ hleD))
            · omega
          have hf'_lt_drop : ∀ b : Fin P.size, gLt (f' b) (drop (g' r)) := fun b => by
            have hle_drop : gLe (f' b) (drop (g' r)) := fun j => by
              by_cases hji : j = i
              · rw [hji]; dsimp [drop, cm1]; rw [gSet_self]
                have := (hlt' r0 b).1 i
                rw [hr0] at this; dsimp [drop, cm1] at this; rw [gSet_self] at this
                exact this
              · dsimp [drop]; rw [gSet_ne _ cm1 hji]; exact (hlt' r b).1 j
            refine ⟨hle_drop, fun heq => ?_⟩
            exact hp ⟨f' b, hf'F b, g' r, hgrF,
              by rw [heq]; dsimp [drop, cm1]; rw [gSet_self],
              hgr_i,
              fun j hji => by rw [heq]; dsimp [drop]; rw [gSet_ne _ cm1 hji]⟩
          have hQgr : Q (g' r) := ⟨hgrF, hgr_i, f', ⟨hf'F, hf'.2⟩, hf'_lt_drop⟩
          have hmin := hYmin (g' r) hQgr
          have hlt_s := gSum_lt_of_gLt hgr_lt_Y
          omega
        · -- Subcase 2b: Y <= g' r -> drop Y < g' r, contradicting antichain A_k
          exact hrne ((hg'A r0 r).mp (hr0 ▸ gLe_trans hDY_lt_Y.1 hsup)).symm
      · let g'' : Fin k → GridN t n := fun r => if r = r0 then Y else g' r
        have hg''F : ∀ r : Fin k, g'' r ∈ F := fun r => by
          dsimp [g'']
          by_cases h : r = r0
          · rw [ite_eq_left h]; exact hYF
          · rw [ite_eq_right h]
            exact (List.mem_cons.mp (hg'CF r)).resolve_left (fun eq =>
              h ((hg'A r r0).mp (by rw [eq, hr0]; exact gLe_refl _)))
        have hg''A : ∀ r1 r2 : Fin k, gLe (g'' r1) (g'' r2) ↔ r1 = r2 := fun r1 r2 => by
          dsimp [g'']
          by_cases h1 : r1 = r0 <;> by_cases h2 : r2 = r0
          · simp only [ite_eq_left h1, ite_eq_left h2]
            exact ⟨fun _ => h1.trans h2.symm, fun _ => gLe_refl _⟩
          · simp only [ite_eq_left h1, ite_eq_right h2]
            exact ⟨fun hl => False.elim (hcmp ⟨r2, h2, Or.inr hl⟩), fun e => False.elim (h2 (e.symm.trans h1))⟩
          · simp only [ite_eq_right h1, ite_eq_left h2]
            exact ⟨fun hl => False.elim (hcmp ⟨r1, h1, Or.inl hl⟩), fun e => False.elim (h1 (e.trans h2))⟩
          · simp only [ite_eq_right h1, ite_eq_right h2]
            exact hg'A r1 r2
        have hlt'' : ∀ r b, gLt (f' b) (g'' r) := fun r b => by
          dsimp [g'']
          by_cases h : r = r0
          · rw [ite_eq_left h]; exact gLt_trans (hr0 ▸ hlt' r0 b) hDY_lt_Y
          · rw [ite_eq_right h]; exact hlt' r b
        exact hsat.2.1 (hasGridInducedCopy_AkP_iff.mpr
          ⟨g'', f', hg''F, hg''A, ⟨hf'F, hf'.2⟩, hlt''⟩)

-- MAIN THEOREM 1: (t - 1) * n + 1 <= sat*([t]^n, A_k * P)
-- for ALL t >= 2, ALL n >= 1, ALL k >= 2, and ALL finite posets P (incl. empty)!
theorem sat_grid_AkP_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (P : FinPoset) {F : List (GridN t n)}
    (hsat : GridPosetSat (posetSum (antichainPoset k) P) F) :
    (t - 1) * n + 1 ≤ F.length := by
  have _ := hn
  have htop := top_mem_AkP_sat (by omega) hk P hsat
  have hFne : F ≠ [] := fun he => by rw [he] at htop; cases htop
  let L : List (Fin n × Nat) :=
    (List.finRange n).flatMap (fun i => (List.range (t - 1)).map (fun j => (i, j + 1)))
  have hLnd : L.Nodup := nodup_flatMap_pair (List.nodup_finRange n)
    (fun i _ => nodup_map_inj (fun a b h => by
      have := congrArg Prod.snd h; dsimp only at this; omega) List.nodup_range)
    (fun i1 _ i2 _ hne p hp1 hp2 => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
      exact hne (congrArg Prod.fst heq).symm)
  have hLlen : L.length = (t - 1) * n := by
    have haux : ∀ xs : List (Fin n),
        (xs.flatMap (fun i => (List.range (t - 1)).map (fun j => (i, j + 1)))).length =
        (t - 1) * xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih,
            List.length_cons, Nat.mul_succ, Nat.add_comm]
    have h := haux (List.finRange n)
    rwa [List.length_finRange] at h
  have h := grid_straddle_lb L.length F L (Nat.le_refl _) hsat.1 hFne hLnd (fun p hp => by
    obtain ⟨i, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp'
    have hjt : j < t - 1 := List.mem_range.mp hj
    exact ⟨by omega, by omega, has_straddle_pair_AkP ht hk P hsat i (j + 1) (by omega) (by omega)⟩)
  omega

-- MAIN THEOREM 2 (order dual): (t - 1) * n + 1 <= sat*([t]^n, P * A_k)
-- for ALL t >= 2, ALL n >= 1, ALL k >= 2, and ALL finite posets P (incl. empty)!
theorem sat_grid_PAk_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (P : FinPoset) {F : List (GridN t n)}
    (hsat : GridPosetSat (posetSum P (antichainPoset k)) F) :
    (t - 1) * n + 1 ≤ F.length := by
  have hrev : GridPosetSat (posetSum (antichainPoset k) (posetOp P)) (F.map gRev) :=
    gridPosetSat_of_iso
      (isPosetIso_trans (posetOp_sum_iso P (antichainPoset k))
        (posetSum_congr_left (posetOp_antichain_iso k)))
      (gridPosetSat_rev hsat)
  have h := sat_grid_AkP_ge ht hk hn (posetOp P) hrev
  simpa [List.length_map] using h

-- ============================================================================
-- Section 5: Corollaries (V_k, Lambda_k, K_{r, s}, A_k, Multipartite Posets)
-- ============================================================================

def forkPoset (k : Nat) : FinPoset := posetSum (antichainPoset k) pointPoset
def dualForkPoset (k : Nat) : FinPoset := posetSum pointPoset (antichainPoset k)
def bipPoset (r s : Nat) : FinPoset := posetSum (antichainPoset r) (antichainPoset s)

theorem sat_grid_Vk_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {F : List (GridN t n)} (hsat : GridPosetSat (forkPoset k) F) :
    (t - 1) * n + 1 ≤ F.length :=
  sat_grid_AkP_ge ht hk hn pointPoset hsat

theorem sat_grid_Lambda_k_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {F : List (GridN t n)} (hsat : GridPosetSat (dualForkPoset k) F) :
    (t - 1) * n + 1 ≤ F.length :=
  sat_grid_PAk_ge ht hk hn pointPoset hsat

theorem sat_grid_Krs_ge {t n r s : Nat} (ht : 2 ≤ t) (hmax : 2 ≤ r ∨ 2 ≤ s) (hn : 1 ≤ n)
    {F : List (GridN t n)} (hsat : GridPosetSat (bipPoset r s) F) :
    (t - 1) * n + 1 ≤ F.length := by
  rcases hmax with hr | hs
  · exact sat_grid_AkP_ge ht hr hn (antichainPoset s) hsat
  · exact sat_grid_PAk_ge ht hs hn (antichainPoset r) hsat

theorem sat_grid_Ak_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {F : List (GridN t n)} (hsat : GridPosetSat (antichainPoset k) F) :
    (t - 1) * n + 1 ≤ F.length :=
  sat_grid_AkP_ge ht hk hn emptyPoset
    (gridPosetSat_of_iso (isPosetIso_symm (posetSum_empty_right_iso (antichainPoset k))) hsat)

def multiPoset : List Nat → FinPoset
  | [] => emptyPoset
  | a :: as => posetSum (antichainPoset a) (multiPoset as)

theorem multiPoset_append_single_iso (pref : List Nat) (k : Nat) :
    IsPosetIso (multiPoset (pref ++ [k])) (posetSum (multiPoset pref) (antichainPoset k)) := by
  induction pref with
  | nil =>
    simp only [List.nil_append, multiPoset]
    refine ⟨fun a => ⟨a.val, by dsimp [posetSum, emptyPoset] at a ⊢; omega⟩,
      fun b => ⟨b.val, by dsimp [posetSum, emptyPoset] at b ⊢; omega⟩,
      fun _ => Fin.ext rfl, fun _ => Fin.ext rfl, fun a b => ?_⟩
    have ha : ¬ (a.val < 0) := by omega
    have hb : ¬ (b.val < 0) := by omega
    have ha' : a.val < k + 0 := a.isLt
    have hb' : b.val < k + 0 := b.isLt
    dsimp only [posetSum, emptyPoset, antichainPoset]
    simp only [dite_eq_left (show a.val < k by omega), dite_eq_left (show b.val < k by omega),
      dite_eq_right ha, dite_eq_right hb]
    exact ⟨fun e => Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega),
           fun e => Fin.ext (by have := congrArg Fin.val e; dsimp only at this; omega)⟩
  | cons a as ih =>
    simp only [List.cons_append, multiPoset]
    exact isPosetIso_trans (posetSum_congr_right ih)
      (isPosetIso_symm (posetSum_assoc_iso (antichainPoset a) (multiPoset as) (antichainPoset k)))

theorem sat_grid_multiPoset_top_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (rest : List Nat) {F : List (GridN t n)} (hsat : GridPosetSat (multiPoset (k :: rest)) F) :
    (t - 1) * n + 1 ≤ F.length :=
  sat_grid_AkP_ge ht hk hn (multiPoset rest) hsat

theorem sat_grid_multiPoset_bot_ge {t n k : Nat} (ht : 2 ≤ t) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (pref : List Nat) {F : List (GridN t n)} (hsat : GridPosetSat (multiPoset (pref ++ [k])) F) :
    (t - 1) * n + 1 ≤ F.length :=
  sat_grid_PAk_ge ht hk hn (multiPoset pref)
    (gridPosetSat_of_iso (multiPoset_append_single_iso pref k) hsat)

-- ============================================================================
-- Section 6: Exact Tightness for A_2, V_2, and Lambda_2 in [t]^n
-- ============================================================================

def chainElem (t n : Nat) (ht : 1 ≤ t) (s : Nat) : GridN t n :=
  fun i => ⟨if (i.val + 1) * (t - 1) ≤ s then t - 1
            else if s ≤ i.val * (t - 1) then 0
            else s - i.val * (t - 1),
    by
      by_cases h1 : (i.val + 1) * (t - 1) ≤ s
      · rw [ite_eq_left h1]; omega
      · rw [ite_eq_right h1]
        by_cases h2 : s ≤ i.val * (t - 1)
        · rw [ite_eq_left h2]; omega
        · rw [ite_eq_right h2]
          have hstep : (i.val + 1) * (t - 1) = i.val * (t - 1) + (t - 1) := by
            rw [Nat.succ_mul]
          omega⟩

theorem chainElem_zero {t n : Nat} (ht : 1 ≤ t) : chainElem t n ht 0 = gBot t n ht := by
  apply gExt; intro i; apply Fin.ext
  dsimp [chainElem, gBot]
  by_cases h1 : (i.val + 1) * (t - 1) ≤ 0
  · rw [ite_eq_left h1]
    have hmul : (i.val + 1) * (t - 1) = 0 := by omega
    rcases Nat.mul_eq_zero.mp hmul with h | h <;> omega
  · simp only [ite_eq_right h1]

theorem chainElem_top {t n : Nat} (ht : 1 ≤ t) :
    chainElem t n ht ((t - 1) * n) = gTop t n ht := by
  apply gExt; intro i; apply Fin.ext
  dsimp [chainElem, gTop]
  have hle : (i.val + 1) * (t - 1) ≤ (t - 1) * n := by
    rw [Nat.mul_comm (t - 1) n]
    exact Nat.mul_le_mul_right (t - 1) (by omega)
  rw [ite_eq_left hle]

theorem chainElem_mono {t n : Nat} (ht : 1 ≤ t) {s1 s2 : Nat} (h : s1 ≤ s2) :
    gLe (chainElem t n ht s1) (chainElem t n ht s2) := fun i => by
  dsimp [chainElem]
  by_cases a1 : (i.val + 1) * (t - 1) ≤ s1
  · have a2 : (i.val + 1) * (t - 1) ≤ s2 := Nat.le_trans a1 h
    rw [ite_eq_left a1, ite_eq_left a2]; exact Nat.le_refl _
  · rw [ite_eq_right a1]
    by_cases a2 : (i.val + 1) * (t - 1) ≤ s2
    · rw [ite_eq_left a2]
      by_cases b1 : s1 ≤ i.val * (t - 1)
      · rw [ite_eq_left b1]; omega
      · rw [ite_eq_right b1]; have hstep : (i.val + 1) * (t - 1) = i.val * (t - 1) + (t - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    · rw [ite_eq_right a2]
      by_cases b1 : s1 ≤ i.val * (t - 1)
      · rw [ite_eq_left b1]
        by_cases b2 : s2 ≤ i.val * (t - 1)
        · rw [ite_eq_left b2]; exact Nat.le_refl _
        · rw [ite_eq_right b2]; omega
      · rw [ite_eq_right b1]
        have b2 : ¬ (s2 ≤ i.val * (t - 1)) := by omega
        rw [ite_eq_right b2]; omega

theorem chainElem_succ_step {t n : Nat} (ht : 2 ≤ t) {s : Nat} (hs : s < (t - 1) * n) :
    ∃ i0 : Fin n,
      (chainElem t n (by omega) (s + 1) i0).val = (chainElem t n (by omega) s i0).val + 1 ∧
      ∀ j : Fin n, j ≠ i0 →
        chainElem t n (by omega) (s + 1) j = chainElem t n (by omega) s j := by
  have hd_pos : 0 < t - 1 := by omega
  have hi0_lt : s / (t - 1) < n := by
    have := Nat.div_lt_of_lt_mul hs; exact this
  let i0 : Fin n := ⟨s / (t - 1), hi0_lt⟩
  have hmod : s = (t - 1) * (s / (t - 1)) + s % (t - 1) := (Nat.div_add_mod s (t - 1)).symm
  have hrem_lt : s % (t - 1) < t - 1 := Nat.mod_lt s hd_pos
  have hlo : i0.val * (t - 1) ≤ s := by
    dsimp [i0]; rw [Nat.mul_comm]; omega
  have hhi : s + 1 ≤ (i0.val + 1) * (t - 1) := by
    dsimp [i0]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (s / (t - 1)) (t - 1)]; omega
  refine ⟨i0, ?_, fun j hji => ?_⟩
  · dsimp [chainElem]
    have hns : ¬ ((i0.val + 1) * (t - 1) ≤ s) := by omega
    rw [ite_eq_right hns]
    by_cases heq1 : (i0.val + 1) * (t - 1) ≤ s + 1
    · rw [ite_eq_left heq1]
      have hstep : (i0.val + 1) * (t - 1) = i0.val * (t - 1) + (t - 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      by_cases hb : s ≤ i0.val * (t - 1)
      · rw [ite_eq_left hb]; omega
      · rw [ite_eq_right hb]; omega
    · rw [ite_eq_right heq1]
      have hns2 : ¬ (s + 1 ≤ i0.val * (t - 1)) := by omega
      rw [ite_eq_right hns2]
      by_cases hb : s ≤ i0.val * (t - 1)
      · rw [ite_eq_left hb]; omega
      · rw [ite_eq_right hb]; omega
  · apply Fin.ext; dsimp [chainElem]
    have hne : j.val ≠ i0.val := fun e => hji (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j.val + 1) * (t - 1) ≤ i0.val * (t - 1) :=
        Nat.mul_le_mul_right (t - 1) (by omega)
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · have h1 : (i0.val + 1) * (t - 1) ≤ j.val * (t - 1) :=
        Nat.mul_le_mul_right (t - 1) (by omega)
      have h2 : ¬ ((j.val + 1) * (t - 1) ≤ s + 1) := by
        have hstep : (j.val + 1) * (t - 1) = j.val * (t - 1) + (t - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have h3 : ¬ ((j.val + 1) * (t - 1) ≤ s) := by omega
      rw [ite_eq_right h2, ite_eq_right h3, ite_eq_left (by omega), ite_eq_left (by omega)]

theorem chainElem_strict {t n : Nat} (ht : 2 ≤ t) {s1 s2 : Nat}
    (hlt : s1 < s2) (hle : s2 ≤ (t - 1) * n) :
    gLt (chainElem t n (by omega) s1) (chainElem t n (by omega) s2) := by
  obtain ⟨i0, hinc, _⟩ := chainElem_succ_step ht (show s1 < (t - 1) * n by omega)
  have h12 : gLe (chainElem t n (by omega) (s1 + 1)) (chainElem t n (by omega) s2) :=
    chainElem_mono (by omega) (show s1 + 1 ≤ s2 by omega)
  refine ⟨chainElem_mono (by omega) (Nat.le_of_lt hlt), fun heq => ?_⟩
  have hval := h12 i0
  have heqi : (chainElem t n (by omega) s1 i0).val = (chainElem t n (by omega) s2 i0).val :=
    congrArg (fun f : GridN t n => (f i0).val) heq
  omega

def canonChain (t n : Nat) (ht : 2 ≤ t) : List (GridN t n) :=
  (List.range ((t - 1) * n + 1)).map (chainElem t n (by omega))

theorem canonChain_length {t n : Nat} (ht : 2 ≤ t) :
    (canonChain t n ht).length = (t - 1) * n + 1 := by
  simp [canonChain]

theorem canonChain_nodup {t n : Nat} (ht : 2 ≤ t) : (canonChain t n ht).Nodup :=
  nodup_map_on (fun s1 h1 s2 h2 heq => by
    have h1' := List.mem_range.mp h1
    have h2' := List.mem_range.mp h2
    rcases Nat.lt_trichotomy s1 s2 with hl | he | hg
    · exact absurd heq (chainElem_strict ht hl (by omega)).2
    · exact he
    · exact absurd heq.symm (chainElem_strict ht hg (by omega)).2) List.nodup_range

theorem canonChain_total {t n : Nat} (ht : 2 ≤ t) {A B : GridN t n}
    (hA : A ∈ canonChain t n ht) (hB : B ∈ canonChain t n ht) :
    gLe A B ∨ gLe B A := by
  obtain ⟨s1, _, rfl⟩ := List.mem_map.mp hA
  obtain ⟨s2, _, rfl⟩ := List.mem_map.mp hB
  rcases Nat.le_total s1 s2 with h | h
  · exact Or.inl (chainElem_mono (by omega) h)
  · exact Or.inr (chainElem_mono (by omega) h)

theorem canonChain_exists_incomp_pair {t n : Nat} (ht : 2 ≤ t)
    {Z : GridN t n} (hZ : Z ∉ canonChain t n ht) :
    ∃ u ∈ canonChain t n ht, ∃ v ∈ canonChain t n ht,
      gLt u Z ∧ gLt u v ∧ ¬ gLe Z v ∧ ¬ gLe v Z := by
  let S : List Nat := (List.range ((t - 1) * n + 1)).filter
    (fun s => @decide (gLe (chainElem t n (by omega) s) Z) (Classical.propDecidable _))
  have h0S : 0 ∈ S := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),
     @decide_eq_true _ (Classical.propDecidable _) (by rw [chainElem_zero]; exact gBot_le _ Z)⟩
  have hSne : S ≠ [] := fun he => by rw [he] at h0S; cases h0S
  obtain ⟨s, hsS, hsmax⟩ := exists_max_in_list id hSne
  have hs_le : s ≤ (t - 1) * n := by
    have := List.mem_range.mp (List.mem_filter.mp hsS).1; omega
  have hus_le : gLe (chainElem t n (by omega) s) Z :=
    @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hsS).2
  have hs_lt : s < (t - 1) * n := by
    by_cases he : s = (t - 1) * n
    · exfalso
      rw [he, chainElem_top] at hus_le
      have hZeq : Z = gTop t n (by omega) := gLe_antisymm (gLe_top _ Z) hus_le
      exact hZ (List.mem_map.mpr ⟨(t - 1) * n, List.mem_range.mpr (by omega),
        by rw [chainElem_top, hZeq]⟩)
    · omega
  let u := chainElem t n (by omega) s
  let v := chainElem t n (by omega) (s + 1)
  have huM : u ∈ canonChain t n ht := List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩
  have hvM : v ∈ canonChain t n ht := List.mem_map.mpr ⟨s + 1, List.mem_range.mpr (by omega), rfl⟩
  have hu_lt_Z : gLt u Z := ⟨hus_le, fun e => hZ (e ▸ huM)⟩
  have hu_lt_v : gLt u v := chainElem_strict ht (by omega) (by omega)
  have hnot_vZ : ¬ gLe v Z := fun hvZ => by
    have hs1S : s + 1 ∈ S := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega), @decide_eq_true _ (Classical.propDecidable _) hvZ⟩
    have := hsmax (s + 1) hs1S; dsimp [id] at this; omega
  obtain ⟨i0, hinc, hoth⟩ := chainElem_succ_step ht hs_lt
  have hZi0 : (Z i0).val = (u i0).val := by
    have h1 := hus_le i0
    by_cases hgt : (u i0).val + 1 ≤ (Z i0).val
    · exfalso; apply hnot_vZ; intro j
      by_cases hji : j = i0
      · rw [hji]
        change (chainElem t n (by omega) (s + 1) i0).val ≤ (Z i0).val
        rw [hinc]; exact hgt
      · have hjeq := hoth j hji
        change (chainElem t n (by omega) (s + 1) j).val ≤ (Z j).val
        rw [hjeq]; exact hus_le j
    · exact Nat.le_antisymm (Nat.le_of_not_lt hgt) h1
  have hnot_Zv : ¬ gLe Z v := fun hZv => by
    apply hu_lt_Z.2
    apply gExt; intro j; apply Fin.ext
    by_cases hji : j = i0
    · rw [hji]; exact hZi0.symm
    · have h1 := hus_le j
      have h2 := hZv j
      change (Z j).val ≤ (chainElem t n (by omega) (s + 1) j).val at h2
      rw [hoth j hji] at h2
      change (chainElem t n (by omega) s j).val = (Z j).val
      omega
  exact ⟨u, huM, v, hvM, hu_lt_Z, hu_lt_v, hnot_Zv, hnot_vZ⟩

-- Exactness 1: canonChain is induced-A_2-saturated in [t]^n (size (t - 1) * n + 1)
theorem canonChain_A2_sat {t n : Nat} (ht : 2 ≤ t) :
    GridPosetSat (antichainPoset 2) (canonChain t n ht) := by
  refine ⟨canonChain_nodup ht, ?_, fun Z hZ => ?_⟩
  · intro ⟨f, hmem, hord⟩
    rcases canonChain_total ht (hmem ⟨0, by dsimp [antichainPoset]; omega⟩) (hmem ⟨1, by dsimp [antichainPoset]; omega⟩) with h | h
    · have hv : (0 : Nat) = 1 := congrArg Fin.val ((hord ⟨0, by dsimp [antichainPoset]; omega⟩ ⟨1, by dsimp [antichainPoset]; omega⟩).mpr h); omega
    · have hv : (1 : Nat) = 0 := congrArg Fin.val ((hord ⟨1, by dsimp [antichainPoset]; omega⟩ ⟨0, by dsimp [antichainPoset]; omega⟩).mpr h); omega
  · obtain ⟨_, _, v, hvM, _, _, hnot_Zv, hnot_vZ⟩ := canonChain_exists_incomp_pair ht hZ
    refine ⟨fun r => if r.val = 0 then Z else v, fun r => ?_, fun r1 r2 => ?_⟩
    · dsimp only
      by_cases h : r.val = 0
      · rw [ite_eq_left h]; exact List.mem_cons_self ..
      · rw [ite_eq_right h]; exact List.mem_cons_of_mem Z hvM
    · dsimp only [antichainPoset] at r1 r2 ⊢
      by_cases h1 : r1.val = 0 <;> by_cases h2 : r2.val = 0
      · simp only [ite_eq_left h1, ite_eq_left h2]
        exact ⟨fun _ => gLe_refl Z, fun _ => Fin.ext (by omega)⟩
      · simp only [ite_eq_left h1, ite_eq_right h2]
        exact ⟨fun e => False.elim (h2 (by rw [← e]; exact h1)), fun hl => False.elim (hnot_Zv hl)⟩
      · simp only [ite_eq_right h1, ite_eq_left h2]
        exact ⟨fun e => False.elim (h1 (by rw [e]; exact h2)), fun hl => False.elim (hnot_vZ hl)⟩
      · simp only [ite_eq_right h1, ite_eq_right h2]
        have hr1 : r1.val < 2 := r1.isLt
        have hr2 : r2.val < 2 := r2.isLt
        exact ⟨fun _ => gLe_refl v, fun _ => Fin.ext (by omega)⟩

-- Exactness 2: canonChain is induced-V_2-saturated in [t]^n (size (t - 1) * n + 1)
theorem canonChain_V2_sat {t n : Nat} (ht : 2 ≤ t) :
    GridPosetSat (forkPoset 2) (canonChain t n ht) := by
  refine ⟨canonChain_nodup ht, ?_, fun Z hZ => ?_⟩
  · intro hc
    obtain ⟨g, _, hgM, hgA, _, _⟩ := hasGridInducedCopy_AkP_iff.mp hc
    rcases canonChain_total ht (hgM ⟨0, by omega⟩) (hgM ⟨1, by omega⟩) with h | h
    · have hv : (0 : Nat) = 1 := congrArg Fin.val ((hgA ⟨0, by omega⟩ ⟨1, by omega⟩).mp h); omega
    · have hv : (1 : Nat) = 0 := congrArg Fin.val ((hgA ⟨1, by omega⟩ ⟨0, by omega⟩).mp h); omega
  · obtain ⟨u, huM, v, hvM, hu_lt_Z, hu_lt_v, hnot_Zv, hnot_vZ⟩ :=
      canonChain_exists_incomp_pair ht hZ
    refine hasGridInducedCopy_AkP_iff.mpr
      ⟨fun r => if r.val = 0 then Z else v,
       fun _ => u,
       fun r => by
         dsimp only
         by_cases h : r.val = 0
         · rw [ite_eq_left h]; exact List.mem_cons_self ..
         · rw [ite_eq_right h]; exact List.mem_cons_of_mem Z hvM,
       fun r1 r2 => by
         dsimp only
         by_cases h1 : r1.val = 0 <;> by_cases h2 : r2.val = 0
         · simp only [ite_eq_left h1, ite_eq_left h2]
           exact ⟨fun _ => Fin.ext (by omega), fun _ => gLe_refl Z⟩
         · simp only [ite_eq_left h1, ite_eq_right h2]
           exact ⟨fun hl => False.elim (hnot_Zv hl), fun e => False.elim (h2 (by rw [← e]; exact h1))⟩
         · simp only [ite_eq_right h1, ite_eq_left h2]
           exact ⟨fun hl => False.elim (hnot_vZ hl), fun e => False.elim (h1 (by rw [e]; exact h2))⟩
         · simp only [ite_eq_right h1, ite_eq_right h2]
           exact ⟨fun _ => Fin.ext (by omega), fun _ => gLe_refl v⟩,
       ⟨fun _ => List.mem_cons_of_mem Z huM,
        fun _ _ => ⟨fun _ => gLe_refl u, fun _ => trivial⟩⟩,
       fun r _ => by
         dsimp only
         by_cases h : r.val = 0
         · rw [ite_eq_left h]; exact hu_lt_Z
         · rw [ite_eq_right h]; exact hu_lt_v⟩

-- Exactness 3: reversed canonChain is induced-Lambda_2-saturated in [t]^n
theorem canonChain_Lambda2_sat {t n : Nat} (ht : 2 ≤ t) :
    GridPosetSat (dualForkPoset 2) ((canonChain t n ht).map gRev) :=
  gridPosetSat_of_iso
    (isPosetIso_trans (posetOp_sum_iso (antichainPoset 2) pointPoset)
      (posetSum_congr_right (posetOp_antichain_iso 2)))
    (gridPosetSat_rev (canonChain_V2_sat ht))

theorem canonChain_rev_length {t n : Nat} (ht : 2 ≤ t) :
    ((canonChain t n ht).map gRev).length = (t - 1) * n + 1 := by
  simp [canonChain_length]

end HypergridAkPSat
