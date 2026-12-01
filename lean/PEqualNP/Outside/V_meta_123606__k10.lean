import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123606__k10.CertificateKernel

abbrev Forest := Nat → Nat × Nat

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Word}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : RowState} {bound : Bound}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List Bound} {state : RowState}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem childStateData {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

end PEqualNP.Outside.V_meta_123606__k10.CertificateKernel

namespace PEqualNP.Outside.V_meta_123606__k10.Certificates
open PEqualNP.Outside.V_meta_123606__k10.CertificateKernel


structure Cert where
  mask : Nat
  goal : Nat
  stock : List Nat
  fuel : Nat
  witnesses : List Witness
  count : Nat
  forest : Forest
  links : DagLinks
  sample : DagSample
  pos : Nat
  neg : Nat

def Cert.fact (c : Cert) : Bound := (c.mask, c.stock, c.fuel + 1, c.goal)
def Cert.states (c : Cert) := dagTrace c.mask c.stock c.fuel c.forest
def Cert.tags (c : Cert) := dagTraceTags c.mask c.sample.2
  (dagTagBases c.stock c.pos c.neg c.sample.2) c.fuel c.forest
def noMoves := dagMoves ([] : List (DagMoveRecord 64))
def Cert.root (c : Cert) (cuts : List Bound) :=
  dagCheckRoots c.mask c.goal none (dagKnownCloses c.goal cuts) c.witnesses
    (dagRef c.count c.states noMoves c.links 0) c.stock c.fuel
def Cert.check (c : Cert) (cuts : List Bound) :=
  dagCheckNode c.mask c.goal none (dagKnownCloses c.goal cuts) c.count
    c.states noMoves c.links c.sample c.tags

def Cert.basic (c : Cert) (cuts : List Bound) : Bool :=
  (c.mask &&& fullMask 64 == c.mask) && (c.goal &&& c.mask == c.goal) &&
  (c.goal != 0 && c.goal != c.mask) && c.stock.all (fun w => w &&& c.mask == w) &&
  decide c.stock.Nodup && c.witnesses.all (essentialB c.mask c.goal c.stock) &&
  cuts.all (fun b => c.mask &&& b.1 == b.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certified (c : Cert) (cuts : List Bound) (known : Known cuts)
    (h : c.basic cuts = true) (root : c.root cuts = true)
    (checked : treeBlock 0 c.count (c.check cuts) = true) :
    Lower c.mask c.stock c.goal (c.fuel+1) := by
  simp only [Cert.basic, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨m, g⟩, pr⟩, st⟩, nd⟩, essentials⟩, subs⟩ := h
  have autos : DagMovesOK c.mask c.goal 64 noMoves := dagMovesOfCheck (by rfl)
  exact lowerDag (width := 64) m g pr (by simp) autos st nd
    (List.all_eq_true.mpr essentials) known subs root checked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem noKnown : Known [] := fun _ h => False.elim (List.not_mem_nil h)

def linkRows (rows : Array (List (Nat × Nat))) : DagLinks := fun p t =>
  let entries := rows[p]?.getD []
  (entries.find? (fun x => x.1 == t)).map (fun x => (x.2, 0))

namespace p14a0k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x14a0, goal := 0x1020, stock := [0xa0,0x420,0x1080,0x1400], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x50140e0c050300e05,4), pos := 0x6699, neg := 0xa5a5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p14a0k2

namespace p280a0k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x280a0, goal := 0x20020, stock := [0xa0,0x8020,0x20080,0x28000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x78440e11078140e05,4), pos := 0xcc33, neg := 0xa5a5 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p280a0k2

namespace p300003k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x300003, goal := 0x100002, stock := [0x3,0x100001,0x200002,0x300000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x502a010a8500001,4), pos := 0xa5a5, neg := 0x6699 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p300003k2

namespace p300c00k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x300c00, goal := 0x100800, stock := [0xc00,0x100400,0x200800,0x300000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x50502a0b0a850140b,4), pos := 0xa5a5, neg := 0x6699 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p300c00k2

namespace p318000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x318000, goal := 0x110000, stock := [0x18000,0x108000,0x210000,0x300000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x78401e140a8402a14,4), pos := 0x5a5a, neg := 0x33cc }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p318000k2

namespace p501400k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x501400, goal := 0x101000, stock := [0x1400,0x100400,0x401000,0x500000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x50502c0c050302c14,4), pos := 0x9696, neg := 0x55aa }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p501400k2

namespace p528000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x528000, goal := 0x120000, stock := [0x28000,0x108000,0x420000,0x500000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x78501e110b0442c14,4), pos := 0x9696, neg := 0x33cc }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p528000k2

namespace pa0000ak2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0000a, goal := 0x800002, stock := [0xa,0x200002,0x800008,0xa00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x185c2a010a85c0601,4), pos := 0xaa55, neg := 0x6969 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa0000ak2

namespace pa00140k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa00140, goal := 0x800040, stock := [0x140,0x200040,0x800100,0xa00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x405c2a06040182a17,4), pos := 0x9966, neg := 0x5a5a }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa00140k2

namespace pa02800k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa02800, goal := 0x800800, stock := [0x2800,0x200800,0x802000,0xa00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0xa82c1a170682c2a17,4), pos := 0x55aa, neg := 0x9696 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa02800k2

namespace pc03000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc03000, goal := 0x801000, stock := [0x3000,0x401000,0x802000,0xc00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0x685c2c0c0b05c1a0c,4), pos := 0xaa55, neg := 0x6969 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc03000k2

namespace pc60000k2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc60000, goal := 0x820000, stock := [0x60000,0x420000,0x840000,0xc00000], fuel := 2
  witnesses := [], count := 4
  forest := fun i => decodeNode 3 7 0xc141418 i
  links := linkRows #[[(3,0),(5,1),(10,2),(12,3)],
    [],
    [],
    [],
    []]
  sample := (0xb0442417090442c17,4), pos := 0x55aa, neg := 0x9696 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc60000k2

namespace p1ce0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ce0, goal := 0x1860, stock := [0xe0,0x420,0x840,0x1080,0x1c00], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x342c i
  links := linkRows #[[(11,0),(26,1)],
    [],
    []]
  sample := (0x50140e0c050300e0b05018140b038180e05,8), pos := 0x74601e818b, neg := 0xac5300ac53 }
def cuts : List Bound := [p14a0k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p14a0k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p1ce0k3

namespace p294a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x294a0, goal := 0x21020, stock := [0xa0,0x1400,0x8420,0x21080,0x28000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 6 0x34914 i
  links := linkRows #[[(5,0),(9,1),(13,2)],
    [],
    [],
    []]
  sample := (0x1e11050441405038440e0c07830140c078140e05,9), pos := 0x1a0de10c3843, neg := 0x10a18f398831 }
def cuts : List Bound := [p14a0k2.c.fact,p280a0k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p280a0k2.claim) p14a0k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p294a0k3

namespace p380e0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x380e0, goal := 0x30060, stock := [0xe0,0x8020,0x10040,0x20080,0x38000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x342c i
  links := linkRows #[[(11,0),(26,1)],
    [],
    []]
  sample := (0x78401e11038400e11078181e05038180e05,8), pos := 0xf050aa050f, neg := 0xcc3300cc33 }
def cuts : List Bound := [p280a0k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p280a0k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p380e0k3

namespace p300063k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x300063, goal := 0x100062, stock := [0x3,0x60,0x100021,0x200042,0x300000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3254 i
  links := linkRows #[[(21,0),(25,1)],
    [],
    []]
  sample := (0xa81800140001800050a8042a140a8140001,8), pos := 0x44a956b209, neg := 0x8e8e710071 }
def cuts : List Bound := [p300003k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p300003k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p300063k3

namespace p300c03k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x300c03, goal := 0x100802, stock := [0x3,0xc00,0x100401,0x200802,0x300000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x14140a82c000b0500400140a8042a140502c0001,9), pos := 0x11475c518429, neg := 0x8c465ce4451 }
def cuts : List Bound := [p300003k2.c.fact,p300c00k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p300c00k2.claim) p300003k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p300c03k3

namespace p300c60k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x300c60, goal := 0x100860, stock := [0x60,0xc00,0x100420,0x200840,0x300000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3458 i
  links := linkRows #[[(22,0),(26,1)],
    [],
    []]
  sample := (0x50502a0b050142a06050182a140502c2a05,8), pos := 0x845aa54239, neg := 0x5555aaaa00 }
def cuts : List Bound := [p300c00k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p300c00k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p300c60k3

namespace p318060k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x318060, goal := 0x110060, stock := [0x60,0x18000,0x108020,0x210040,0x300000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3458 i
  links := linkRows #[[(22,0),(26,1)],
    [],
    []]
  sample := (0x78401e140a8182a10078181e050a8502a05,8), pos := 0x42b847902d, neg := 0x3333cccc00 }
def cuts : List Bound := [p318000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p318000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p318060k3

namespace p318c00k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x318c00, goal := 0x110800, stock := [0xc00,0x18000,0x108400,0x210800,0x300000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1e100785014140a82c14100a8402a140782c140b,9), pos := 0xc49db123023, neg := 0x2c1674f0451 }
def cuts : List Bound := [p300c00k2.c.fact,p318000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p318000k2.claim) p300c00k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p318c00k3

namespace p5014a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5014a0, goal := 0x101020, stock := [0xa0,0x1400,0x100420,0x401080,0x500000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 6 0x38a18 i
  links := linkRows #[[(6,0),(10,1),(14,2)],
    [],
    [],
    []]
  sample := (0x1414050140e140b0300e0c0b014140c0b0500e05,9), pos := 0x1421a72c6889, neg := 0x2a3de130851 }
def cuts : List Bound := [p14a0k2.c.fact,p501400k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p501400k2.claim) p14a0k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p5014a0k3

namespace p5280a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5280a0, goal := 0x120020, stock := [0xa0,0x28000,0x108020,0x420080,0x500000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 6 0x38a18 i
  links := linkRows #[[(6,0),(10,1),(14,2)],
    [],
    [],
    []]
  sample := (0x1e14078440e140b0440e110b0141e050b0500e05,9), pos := 0x1425853d600d, neg := 0x2a3de130851 }
def cuts : List Bound := [p280a0k2.c.fact,p528000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p528000k2.claim) p280a0k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p5280a0k3

namespace p529400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x529400, goal := 0x121000, stock := [0x1400,0x28000,0x108400,0x421000,0x500000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x1e14050501e11050442c110b0301e0c050302c14,9), pos := 0x1813f604e00e, neg := 0x190cf9a88a2 }
def cuts : List Bound := [p501400k2.c.fact,p528000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p528000k2.claim) p501400k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p529400k3

namespace p701c00k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x701c00, goal := 0x101800, stock := [0x1c00,0x100400,0x200800,0x401000,0x700000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x13240c i
  links := linkRows #[[(3,0),(18,1),(19,2)],
    [],
    [],
    []]
  sample := (0x14140b02c2a0b0b0302a0c050302c140a850140b,9), pos := 0x1061c3060cf9, neg := 0xf65214a1309 }
def cuts : List Bound := [p300c00k2.c.fact,p501400k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p501400k2.claim) p300c00k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p701c00k3

namespace p738000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x738000, goal := 0x130000, stock := [0x38000,0x108000,0x210000,0x420000,0x700000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x13240c i
  links := linkRows #[[(3,0),(18,1),(19,2)],
    [],
    [],
    []]
  sample := (0x1e10078501e110b0442c100a8402c140a8502a11,9), pos := 0x8630c610d79, neg := 0x3f1a02f81c0 }
def cuts : List Bound := [p318000k2.c.fact,p528000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p528000k2.claim) p318000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p738000k3

namespace pa0014ak3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0014a, goal := 0x800042, stock := [0xa,0x140,0x200042,0x800108,0xa00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x10170a81810060185c06060a80410010a85c0601,9), pos := 0x12291375a00d, neg := 0x8abaa2a8831 }
def cuts : List Bound := [pa0000ak2.c.fact,pa00140k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa00140k2.claim) pa0000ak2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa0014ak3

namespace pa0280ak3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa0280a, goal := 0x800802, stock := [0xa,0x2800,0x200802,0x802008,0xa00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x2a0b0685c06170682c2a01068042a170182c0601,9), pos := 0xc4624ee4419, neg := 0x11475c515043 }
def cuts : List Bound := [pa0000ak2.c.fact,pa02800k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa02800k2.claim) pa0000ak2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa0280ak3

namespace pa02940k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xa02940, goal := 0x800840, stock := [0x140,0x2800,0x200840,0x802100,0xa00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x10170a82c1a170a8181a06040181a0b0402c2a17,9), pos := 0x141a0af90c38, neg := 0xa1af284a90a }
def cuts : List Bound := [pa00140k2.c.fact,pa02800k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa02800k2.claim) pa00140k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pa02940k3

namespace pb0000bk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb0000b, goal := 0x900002, stock := [0xb,0x100001,0x200002,0x800008,0xb00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x152814 i
  links := linkRows #[[(5,0),(20,1),(21,2)],
    [],
    [],
    []]
  sample := (0x17018500617000502a010a85c2a14018040001,9), pos := 0x1eca404d4813, neg := 0x1c6107243e3 }
def cuts : List Bound := [p300003k2.c.fact,pa0000ak2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa0000ak2.claim) p300003k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pb0000bk3

namespace pb00160k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb00160, goal := 0x900060, stock := [0x160,0x100020,0x200040,0x800100,0xb00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 7 0x3834 i
  links := linkRows #[[(13,0),(28,1)],
    [],
    []]
  sample := (0x405c10140a8181006040142a170a8502a05,8), pos := 0xc684304b39, neg := 0x27d82700d8 }
def cuts : List Bound := [pa00140k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pa00140k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pb00160k3

namespace pb02c00k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb02c00, goal := 0x900800, stock := [0x2c00,0x100400,0x200800,0x802000,0xb00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x152814 i
  links := linkRows #[[(5,0),(20,1),(21,2)],
    [],
    [],
    []]
  sample := (0x1417050502a0b0685c1a140682c2a170a850140b,9), pos := 0x1b6921252449, neg := 0x461c11b03b9 }
def cuts : List Bound := [p300c00k2.c.fact,pa02800k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pa02800k2.claim) p300c00k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pb02c00k3

namespace pc63000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc63000, goal := 0x821000, stock := [0x3000,0x60000,0x421000,0x842000,0xc00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1c3050 i
  links := linkRows #[[(20,0),(24,1),(28,2)],
    [],
    [],
    []]
  sample := (0x240c0685c2c11068442c0c0905c24110b05c1a0c,9), pos := 0x8a455d4c911, neg := 0x52d694a18a1 }
def cuts : List Bound := [pc03000k2.c.fact,pc60000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc60000k2.claim) pc03000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pc63000k3

namespace pd03400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd03400, goal := 0x901000, stock := [0x3400,0x100400,0x401000,0x802000,0xd00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x152814 i
  links := linkRows #[[(5,0),(20,1),(21,2)],
    [],
    [],
    []]
  sample := (0x1417050501a17068502c0c050302c170b0501a0c,9), pos := 0x1e6a20654419, neg := 0x163085b11e9 }
def cuts : List Bound := [p501400k2.c.fact,pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc03000k2.claim) p501400k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd03400k3

namespace pd68000k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd68000, goal := 0x920000, stock := [0x68000,0x108000,0x420000,0x840000,0xd00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x152814 i
  links := linkRows #[[(5,0),(20,1),(21,2)],
    [],
    [],
    []]
  sample := (0x1e14078442c110905c1e170905024110b05c2c14,9), pos := 0x13b1931212c4, neg := 0x431610f21bc }
def cuts : List Bound := [p528000k2.c.fact,pc60000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc60000k2.claim) p528000k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd68000k3

namespace pe03800k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe03800, goal := 0x801800, stock := [0x3800,0x200800,0x401000,0x802000,0xe00000], fuel := 3
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x193024 i
  links := linkRows #[[(9,0),(24,1),(25,2)],
    [],
    [],
    []]
  sample := (0x2c0b0a82c1a170b0302a0c0682c2c170a85c1a0c,9), pos := 0x46230c711b9, neg := 0x1b624c912449 }
def cuts : List Bound := [pa02800k2.c.fact,pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pc03000k2.claim) pa02800k2.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pe03800k3

namespace p318c60k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x318c60, goal := 0x110860, stock := [0x60,0xc00,0x18000,0x108420,0x210840,0x300000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1e100785014140a82c1405050402a060a8401e06050181e050a8501e0b0502c2a05,15), pos := 0x18044be668330a004030571, neg := 0x4c48989eced8150b110000 }
def cuts : List Bound := [p300c60k3.c.fact,p318c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p318c00k3.claim) p300c60k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p318c60k4

namespace p5294a0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x5294a0, goal := 0x121020, stock := [0xa0,0x1400,0x28000,0x108420,0x421080,0x500000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x78501414078441411050140e140b0440e110b0300e0c0b0141e0c050301e050b0500e05,16), pos := 0xc40233d8cc27330000d80825, neg := 0x2a207e3f81ca01458080541 }
def cuts : List Bound := [p294a0k3.c.fact,p5014a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p5014a0k3.claim) p294a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p5294a0k4

namespace pc63180k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xc63180, goal := 0x821000, stock := [0x180,0x3000,0x60000,0x421080,0x842100,0xc00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x1017090301a170b0441a11040440e110b0300e0c0905c24110b05c0e1706830100c,15), pos := 0x2816502c5fa63c410618000, neg := 0x4447633139880c0a014345 }
def cuts : List Bound := [pc63000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pc63000k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pc63180k3

namespace pf0000fk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf0000f, goal := 0x900002, stock := [0xf,0x100001,0x200002,0x400004,0x800008,0xf00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x17018502c010105c04140185c00140a80404010b05c2a170b0502a14018040001,15), pos := 0x379e4a300000430d28610c3, neg := 0x85e220238d00252080ef43 }
def cuts : List Bound := [pb0000bk3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pb0000bk3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf0000fk3

namespace pf03c00k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf03c00, goal := 0x901800, stock := [0x3c00,0x100400,0x200800,0x401000,0x802000,0xf00000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x505c14140b02c2a0b0685c1a140b0302a0c050301a0b0b05c2a170b0502a1406830140b,16), pos := 0xcc3c883003823041440c33c3, neg := 0x333c0c4222281114c081ccc3 }
def cuts : List Bound := [p701c00k3.c.fact,pb02c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pb02c00k3.claim) p701c00k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf03c00k4

namespace p39ce0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x39ce0, goal := 0x31860, stock := [0xe0,0x1c00,0x8420,0x10840,0x21080,0x38000], fuel := 4
  witnesses := [], count := 3
  forest := fun i => decodeNode 2 7 0x1962d4 i
  links := linkRows #[[(21,0)],
    [(17,1),(25,2)],
    [],
    []]
  sample := (0x78401e11050440e10050140e11050400e0c07830140c0382c1e06050181e050782c140b038180e05,18), pos := 0xf60019700923b8201101e302073, neg := 0xc0960548300003ab7c2a4905483 }
def cuts : List Bound := [p1ce0k3.c.fact,p294a0k3.c.fact,p380e0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown noKnown p380e0k3.claim) p294a0k3.claim) p1ce0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p39ce0k4

namespace p6b5a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x6b5a0, goal := 0x21020, stock := [0x1a0,0x3400,0x8420,0x21080,0x42100,0x68000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x78441411090302405050141a11040440e11038301005090441e0c050301e0506830100c068140e05,18), pos := 0xc72000000e7bb06113209b06113, neg := 0xb0340d98e0180720704c0a80f05 }
def cuts : List Bound := [p294a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p294a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p6b5a0k3

namespace p7000e7k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x7000e7, goal := 0x100062, stock := [0x7,0xe0,0x100021,0x200042,0x400084,0x700000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 15 0xc5164d200e402f005c00b40078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(28,4),(2356,5)],
    [(1576,6)],
    [(28,6)],
    []]
  sample := (0xb0040e14010502a060b0140405000500006000142a010380404010b0502a140b0180e06010182a05038140001,20), pos := 0x620c000000917396e8c61d83e80701, neg := 0x984e4ec3ba10444038014021227909 }
def cuts : List Bound := [p300063k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p300063k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p7000e7k4

namespace p701c07k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x701c07, goal := 0x101802, stock := [0x7,0x1c00,0x100401,0x200802,0x401004,0x700000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x24d1fb1a3f3307cc68f58a1d310306285c638b18a1418a220084463c68c50d0041a620300504710084a01063c20638400d0800e109341e0383c040780e0e0101c0503404860150b0121726828ca05315096281203a240484b150802a10024224d039940701c0ec5419880318a0601e0c03a1807030090662a0ac4014c5028150501e0a02414040281a04028060240cca410090292c02c4004ca408090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(809,17),(1568,18),(2348,19)],
    [(18,20),(809,21),(1577,19)],
    [(18,22),(40,23),(1577,18)],
    [(52,24)],
    [(16,25),(18,26),(30,27),(42,28),(788,29),(1568,30),(1578,31)],
    [(8,28),(18,32),(28,33),(29,34),(30,35),(788,36),(1568,37),(1578,38),(2348,16)],
    [(28,39),(808,40),(2356,41)],
    [(18,42),(42,43),(797,30),(1578,44)],
    [(8,43),(18,45),(29,46),(797,37),(1576,47),(1578,48),(2348,20)],
    [(808,49),(2356,50)],
    [(18,51),(42,52),(797,29)],
    [(8,52),(18,53),(797,36),(2348,22)],
    [(40,54)],
    [(16,55),(28,56)],
    [(16,57),(28,58),(2356,59)],
    [(28,60),(52,61),(796,62),(1596,63),(2368,64),(3136,65)],
    [(40,66)],
    [(16,66)],
    [],
    [],
    [],
    [],
    [],
    [(1568,67)],
    [],
    [(8,68),(788,69),(798,70)],
    [],
    [],
    [],
    [],
    [(16,69)],
    [(16,70)],
    [],
    [(8,71),(788,72),(1568,66)],
    [],
    [],
    [(16,71)],
    [],
    [],
    [(1576,73)],
    [],
    [(28,73)],
    [(28,69)],
    [(796,74)],
    [(28,74)],
    [(1576,75)],
    [],
    [(8,74),(18,75),(1568,76)],
    [],
    [],
    [],
    [],
    [],
    [(28,71)],
    [],
    [],
    [],
    [(1576,77)],
    [],
    [(16,77)],
    [(1588,78)],
    [(816,79)],
    [(1588,80),(2356,81)],
    [(52,79)],
    [(28,78),(796,80)],
    [(796,81)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x50502c0b0a82c2c01010502c0c0a830040c0002c140100050140c00030040b0a80404010b0502a140502c0001,20), pos := 0x8820c0718070c738820c679c210431, neg := 0x7602c5d0582202480f838050209ad1 }
def cuts : List Bound := [p300c03k3.c.fact,p701c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p701c00k3.claim) p300c03k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end p701c07k5

namespace p701ce0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x701ce0, goal := 0x101860, stock := [0xe0,0x1c00,0x100420,0x200840,0x401080,0x700000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x24d2a634a8042902898022301c81881f3146007583144c0753c4042501031c400d109343ccd0f01c3c070e01c34040b93428ca0a01c298a093292407499341cca0732918074601c180d0401c10ca4201e08070232904078103f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(30,16),(809,17)],
    [(28,18),(30,19),(809,20)],
    [],
    [(28,21),(52,22)],
    [],
    [(28,23),(29,24),(809,25)],
    [(808,26),(2356,27)],
    [],
    [(29,28),(809,29),(1576,30)],
    [(28,31),(808,32),(2356,33)],
    [(16,34)],
    [],
    [(28,35)],
    [(28,36)],
    [(28,37),(820,38),(2356,39)],
    [(52,40),(796,41),(2368,42),(3136,43)],
    [],
    [],
    [(29,44),(788,45)],
    [],
    [(28,44)],
    [],
    [],
    [(29,46),(788,47)],
    [],
    [(28,46)],
    [],
    [],
    [],
    [],
    [(1568,48)],
    [(28,49)],
    [(16,49)],
    [],
    [(8,50)],
    [],
    [],
    [(40,51)],
    [(16,51)],
    [],
    [(16,52)],
    [(40,52),(1588,53),(2356,54)],
    [(796,53)],
    [(796,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x50502c0b0a82c1405038502c0c0a8300e0c0a8182c05050300e0b050182c140a850140b0b0180e060a8140e05,20), pos := 0x88060072006099c984636731010c8f, neg := 0x66c6a4d54d22822902909029009105 }
def cuts : List Bound := [p1ce0k3.c.fact,p300c60k3.c.fact,p5014a0k3.c.fact,p701c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p701c00k3.claim) p5014a0k3.claim) p300c60k3.claim) p1ce0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end p701ce0k5

namespace p7380e0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x7380e0, goal := 0x130060, stock := [0xe0,0x38000,0x108020,0x210040,0x420080,0x700000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x24d2a634a8042902898022301c81881f3146007583144c0753c4042501031c400d109343ccd0f01c3c070e01c34040b93428ca0a01c298a093292407499341cca0732918074601c180d0401c10ca4201e08070232904078103f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(30,16),(809,17)],
    [(28,18),(30,19),(809,20)],
    [],
    [(28,21),(52,22)],
    [],
    [(28,23),(29,24),(809,25)],
    [(808,26),(2356,27)],
    [],
    [(29,28),(809,29),(1576,30)],
    [(28,31),(808,32),(2356,33)],
    [(16,34)],
    [],
    [(28,35)],
    [(28,36)],
    [(28,37),(820,38),(2356,39)],
    [(52,40),(796,41),(2368,42),(3136,43)],
    [],
    [],
    [(29,44),(788,45)],
    [],
    [(28,44)],
    [],
    [],
    [(29,46),(788,47)],
    [],
    [(28,46)],
    [],
    [],
    [],
    [],
    [(1568,48)],
    [(28,49)],
    [(16,49)],
    [],
    [(8,50)],
    [],
    [],
    [(40,51)],
    [(16,51)],
    [],
    [(16,52)],
    [(40,52),(1588,53),(2356,54)],
    [(796,53)],
    [(796,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x78401e14078440e10038502c11038442a060b0142c100a8401e06078142c140a8502a110b0180e060a8140e05,20), pos := 0x48060260109170c488e3b66100198f, neg := 0x5e7a1ec4d01232e0180e01801a005 }
def cuts : List Bound := [p380e0k3.c.fact,p318060k3.c.fact,p5280a0k3.c.fact,p738000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p738000k3.claim) p5280a0k3.claim) p318060k3.claim) p380e0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end p7380e0k5

namespace p739c00k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x739c00, goal := 0x131800, stock := [0x1c00,0x38000,0x108400,0x210800,0x421000,0x700000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x78401e14050501e11050442c0b0a82c2c11050402c0c0a8302c100a8401e0c050302c140a8502a110782c140b,20), pos := 0x600181966486983600189998406663, neg := 0x779c055100228cf8863d004228821 }
def cuts : List Bound := [p318c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p318c00k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p739c00k3

namespace pb0016bk5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb0016b, goal := 0x900062, stock := [0xb,0x160,0x100021,0x200042,0x800108,0xb00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2b634a98d29028918a2231e78021e3147188140284cc51194040cd100344007100283c070f334380a0e01c3a4d0d31c340a0d62a30048c010318a8b01c2c048b31c298d0701c1cca8601e18ca8532814078531c10c70203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(796,16)],
    [],
    [(796,17)],
    [(30,18),(808,19),(810,20)],
    [(30,21),(810,22)],
    [(28,23),(1588,24)],
    [],
    [],
    [(796,25)],
    [(18,26),(28,27),(1578,28)],
    [(16,29),(18,30),(1578,31)],
    [(40,32),(796,33),(2356,34)],
    [(28,35),(40,36),(820,37)],
    [(28,38),(40,39)],
    [(28,40),(52,41),(820,42),(2368,43)],
    [(788,44)],
    [],
    [(40,45)],
    [(18,45),(1568,46)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(788,47)],
    [],
    [(8,48),(798,49)],
    [],
    [(16,49)],
    [],
    [(1576,50)],
    [(796,50)],
    [(40,51)],
    [],
    [(16,51)],
    [],
    [],
    [(1588,52)],
    [(1588,53)],
    [(1588,54)],
    [(28,52),(40,53),(808,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c00170185010140a8181006040140617000500606000180605000142a01040042a170a8502a05018040001,20), pos := 0xf1818c10100c6633298c0e78400063, neg := 0x805cb75220805c40a819602061f83 }
def cuts : List Bound := [p300063k3.c.fact,pa0014ak3.c.fact,pb0000bk3.c.fact,pb00160k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pb00160k3.claim) pb0000bk3.claim) pa0014ak3.claim) p300063k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pb0016bk5

namespace pb02c0bk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb02c0b, goal := 0x900802, stock := [0xb,0x2c00,0x100401,0x200802,0x802008,0xb00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x505c00170505006140a82c1a1706850000b050040617000501a0b0a8041a010a85c2a140502c060b018040001,20), pos := 0xf6630c4420099cf322100910c008c3, neg := 0x80b016546080b0e1a09a694851607 }
def cuts : List Bound := [p300c03k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p300c03k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pb02c0bk3

namespace pb02d60k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xb02d60, goal := 0x900860, stock := [0x160,0x2c00,0x100420,0x200840,0x802100,0xb00000], fuel := 5
  witnesses := [], count := 55
  forest := fun i => decodeNode 6 18 0x18d2b634a98d29028998a213147cc79b0086d881602854c51194040cd1031c400d103343c0a0f01c3c0a0e01c3a4d0d32834070d62a30070c012318a8b0122c040b01c298d0731c1cca8632818078632a14078501c10070203f000f8003d000ec003a000e40037000d80035000bc002e000b4001f0006c00170003c0 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [],
    [(28,16)],
    [],
    [(28,17)],
    [(30,18),(810,19)],
    [(30,20),(808,21),(810,22)],
    [(796,23),(1588,24)],
    [],
    [],
    [(28,25)],
    [(16,26),(18,27),(1578,28)],
    [(18,29),(28,30),(1578,31)],
    [(28,32),(808,33),(2356,34)],
    [(28,35),(40,36)],
    [(28,37),(40,38),(820,39)],
    [(52,40),(796,41),(820,42),(2368,43)],
    [(788,44)],
    [],
    [],
    [],
    [(40,45)],
    [(18,45),(1568,46)],
    [],
    [],
    [],
    [],
    [(8,47),(798,48)],
    [],
    [(16,48)],
    [],
    [(788,49)],
    [],
    [(1576,50)],
    [],
    [(28,50)],
    [],
    [],
    [(40,51)],
    [],
    [(16,51)],
    [(1588,52)],
    [(1588,53)],
    [(1588,54)],
    [(40,52),(796,53),(808,54)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c1417050502a0b050141a170685010140a8181a060401810050682c100b050182a170a850140b0a8141a05,20), pos := 0xe7018c401010ee42b10b100c408f23, neg := 0x1081a877c11081a680246e4a581340 }
def cuts : List Bound := [p300c60k3.c.fact,pa02940k3.c.fact,pb00160k3.c.fact,pb02c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pb02c00k3.claim) pb00160k3.claim) pa02940k3.claim) p300c60k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52))))
end pb02d60k5

namespace pd001adk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd001ad, goal := 0x900020, stock := [0xd,0x1a0,0x100021,0x400084,0x800108,0xd00000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 8 0x71d8 i
  links := linkRows #[[(54,0)],
    [(28,1)],
    []]
  sample := (0x405c0017018500417040500e14010502c050401404050185c00140181400050b05c0e170b0500e05,18), pos := 0xfe33b408c00000bf7301cc40000, neg := 0x102aa2a01743d00508c815c9f0 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end pd001adk3

namespace pd0340dk3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd0340d, goal := 0x901000, stock := [0xd,0x3400,0x100401,0x401004,0x802008,0xd00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x505c0017050500614018301a170105c1a14010502c0c01030061700050140c000302c170b0501a0c,18), pos := 0xf799b184408664c622086640000, neg := 0x418744102e1b8038a50456ae8 }
def cuts : List Bound := [pd03400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pd03400k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pd0340dk3

namespace pd035a0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd035a0, goal := 0x901020, stock := [0x1a0,0x3400,0x100420,0x401080,0x802100,0xd00000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d20b1a3f0187c020f4ca1d18a3301d66628b40415310253144a0387c0a0d31013314260224e500819a1032420638400d08014106341e6683c0a078140e9341a650358a861948c01d18038318a858150b02814652240a8400e086340e6381c0a03b14866200c65418ca43194063140c022198802995053140a054140a0200e043290603c0c048180f020120525805880098e8102a020500407808090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(30,17),(40,18),(42,19),(797,20),(1568,21),(2348,22)],
    [(18,23),(30,24),(1577,22)],
    [(18,25),(30,26),(809,27),(1577,21)],
    [(28,28),(40,29)],
    [(42,30),(788,31),(810,32),(1568,33)],
    [(8,30),(17,34),(788,35),(808,36),(809,37),(810,38),(1568,39),(1577,40),(2348,16)],
    [(40,41),(796,42),(1588,43)],
    [(28,44),(42,45),(797,33)],
    [(8,45),(797,39),(809,46),(2348,23)],
    [(40,47)],
    [(42,48),(797,31),(1578,49)],
    [(8,48),(28,50),(29,51),(797,35),(809,52),(1578,53),(2348,25)],
    [(808,54),(2356,55)],
    [(40,56)],
    [(40,57),(820,58),(1588,59)],
    [(40,60),(52,61),(796,62),(804,63),(820,64),(2368,65)],
    [],
    [],
    [(17,66),(788,67),(1568,68)],
    [],
    [(40,66)],
    [(28,67)],
    [],
    [],
    [],
    [(40,69)],
    [(808,67)],
    [(16,69)],
    [],
    [],
    [(28,70)],
    [],
    [(28,70)],
    [],
    [],
    [],
    [(8,70),(788,71),(1568,72)],
    [],
    [],
    [(808,71)],
    [],
    [(16,73)],
    [(28,73)],
    [],
    [(788,74)],
    [],
    [(796,71)],
    [],
    [],
    [],
    [(29,75),(788,76),(1568,69)],
    [],
    [(28,75)],
    [],
    [],
    [],
    [],
    [(808,77)],
    [],
    [(28,77)],
    [(16,78)],
    [(24,79)],
    [(28,78),(1588,80)],
    [(40,79)],
    [(1588,81)],
    [(796,80),(808,81)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c14170505014050685c1a14040500e140b0300e0c0b0141005050302c170385c2c1406830100c068140e05,20), pos := 0xef070c806000c8c3731300c8c10303, neg := 0xa508e10e01e71700807c08a83525 }
def cuts : List Bound := [p5014a0k3.c.fact,pd03400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pd03400k3.claim) p5014a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end pd035a0k5

namespace pd681a0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd681a0, goal := 0x920020, stock := [0x1a0,0x68000,0x108020,0x420080,0x840100,0xd00000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d20b1a3f0187c020f4ca1d18a3301d66628b40415310253144a0387c0a0d31013314260224e500819a1032420638400d08014106341e6683c0a078140e9341a650358a861948c01d18038318a858150b02814652240a8400e086340e6381c0a03b14866200c65418ca43194063140c022198802995053140a054140a0200e043290603c0c048180f020120525805880098e8102a020500407808090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(30,17),(40,18),(42,19),(797,20),(1568,21),(2348,22)],
    [(18,23),(30,24),(1577,22)],
    [(18,25),(30,26),(809,27),(1577,21)],
    [(28,28),(40,29)],
    [(42,30),(788,31),(810,32),(1568,33)],
    [(8,30),(17,34),(788,35),(808,36),(809,37),(810,38),(1568,39),(1577,40),(2348,16)],
    [(40,41),(796,42),(1588,43)],
    [(28,44),(42,45),(797,33)],
    [(8,45),(797,39),(809,46),(2348,23)],
    [(40,47)],
    [(42,48),(797,31),(1578,49)],
    [(8,48),(28,50),(29,51),(797,35),(809,52),(1578,53),(2348,25)],
    [(808,54),(2356,55)],
    [(40,56)],
    [(40,57),(820,58),(1588,59)],
    [(40,60),(52,61),(796,62),(804,63),(820,64),(2368,65)],
    [],
    [],
    [(17,66),(788,67),(1568,68)],
    [],
    [(40,66)],
    [(28,67)],
    [],
    [],
    [],
    [(40,69)],
    [(808,67)],
    [(16,69)],
    [],
    [],
    [(28,70)],
    [],
    [(28,70)],
    [],
    [],
    [],
    [(8,70),(788,71),(1568,72)],
    [],
    [],
    [(808,71)],
    [],
    [(16,73)],
    [(28,73)],
    [],
    [(788,74)],
    [],
    [(796,71)],
    [],
    [],
    [],
    [(29,75),(788,76),(1568,69)],
    [],
    [(28,75)],
    [],
    [],
    [],
    [],
    [(808,77)],
    [],
    [(28,77)],
    [(16,78)],
    [(24,79)],
    [(28,78),(1588,80)],
    [(40,79)],
    [(1588,81)],
    [(796,80),(808,81)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c1e14078442405040500e140b0441011038442c050401424170785c2414090441e050b05c0e170b0500e05,20), pos := 0xcc1ce8018c238205c6532382010611, neg := 0x240a9936006c0f60090701f08da05 }
def cuts : List Bound := [p5280a0k3.c.fact,pd68000k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pd68000k3.claim) p5280a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end pd681a0k5

namespace pd6b400k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd6b400, goal := 0x921000, stock := [0x3400,0x68000,0x108400,0x421000,0x842000,0xd00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x505c1e14050501e1105044240c0685c1a140b0441a110b03024170785c2414090441e0c050302c170b0501a0c,20), pos := 0xe31c6821841ce396104218c2004219, neg := 0xa060756100a06f8098541f0ab409 }
def cuts : List Bound := [p529400k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p529400k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pd6b400k3

namespace pe001cek3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe001ce, goal := 0x800042, stock := [0xe,0x1c0,0x200042,0x400084,0x800108,0xe00000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x405c2c010105c2a06040180617018182a01040040e01010042c170a85c0e170b0180e06010180601,18), pos := 0xa41c29070000016f8f1a0390781, neg := 0x511a23a0160778442088c509883 }
def cuts : List Bound := [pa0014ak3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown pa0014ak3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pe001cek3

namespace pe0380ek5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe0380e, goal := 0x801802, stock := [0xe,0x3800,0x200802,0x401004,0x802008,0xe00000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d1f99a3f3347d260f4ca1db103402866038c0ca16004263144203c84021080e1d01c28c404b0f084a01064020668400d08014106341e0503c04078140e0101cc6834c7069950c3281803c3004461950b02a1603c2d8d0518e0a0281465424c50480f0901212022240404995083141005420078400e08012100501cc7430090631d0a0541404828140431d060240d880118e8201204c52040a008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(40,17),(1577,18)],
    [(18,19),(797,20),(1568,21),(2348,18)],
    [(18,22),(797,23),(1578,21)],
    [(40,24)],
    [(18,25),(42,26),(797,27)],
    [(8,26),(18,28),(797,29),(2348,16)],
    [(40,30)],
    [(18,31),(28,32),(30,33),(42,34),(788,35),(810,36),(1568,27)],
    [(8,34),(16,37),(17,38),(18,39),(30,40),(788,41),(810,42),(1568,29),(2348,19)],
    [(40,43),(796,44),(1588,45)],
    [(30,46),(42,47),(798,35),(810,48)],
    [(8,47),(17,49),(30,50),(798,41),(808,51),(810,52),(2348,22)],
    [(796,53),(1588,54)],
    [(16,55),(40,56)],
    [(16,57),(40,58),(1588,59)],
    [(40,60),(52,61),(820,62),(1600,63),(2368,64),(3132,65)],
    [],
    [(1568,66)],
    [],
    [(28,67)],
    [(16,67)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,68)],
    [(16,68)],
    [],
    [],
    [(8,69),(30,70),(788,71)],
    [],
    [],
    [(16,69)],
    [(16,70)],
    [(8,72),(788,68),(1568,67)],
    [],
    [],
    [],
    [],
    [],
    [(808,73)],
    [],
    [(28,73)],
    [(16,69)],
    [(28,74)],
    [(28,74)],
    [],
    [(40,75)],
    [(8,74),(18,75),(1568,76)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,77)],
    [(28,77)],
    [(2352,78)],
    [(820,79)],
    [(820,80),(1588,81)],
    [(40,79),(808,80)],
    [(808,81)],
    [(40,78)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x18302c0b0a82c2c010685c04170b0302a0c0103006170682c040b0a8041a01010042c170a85c1a0c0182c0601,20), pos := 0xc4180c41883804703e3e3b06100e1, neg := 0x730988864756930210880824484d23 }
def cuts : List Bound := [pa0280ak3.c.fact,pe03800k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pe03800k3.claim) pa0280ak3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end pe0380ek5

namespace pe039c0k5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xe039c0, goal := 0x801840, stock := [0x1c0,0x3800,0x200840,0x401080,0x802100,0xe00000], fuel := 5
  witnesses := [], count := 82
  forest := fun i => decodeNode 7 19 0x18d1f99a3f3347d260f4ca1db103402866038c0ca16004263144203c84021080e1d01c28c404b0f084a01064020668400d08014106341e0503c04078140e0101cc6834c7069950c3281803c3004461950b02a1603c2d8d0518e0a0281465424c50480f0901212022240404995083141005420078400e08012100501cc7430090631d0a0541404828140431d060240d880118e8201204c52040a008090103f0007c000f4001d8003a00072000dc001b000350005e000b800168001f000360005c000780 i
  links := linkRows #[[(15,0),(23,1),(27,2),(31,3),(45,4),(46,5),(47,6),(53,7),(54,8),(55,9),(57,10),(58,11),(59,12),(61,13),(62,14),(63,15)],
    [(18,16),(40,17),(1577,18)],
    [(18,19),(797,20),(1568,21),(2348,18)],
    [(18,22),(797,23),(1578,21)],
    [(40,24)],
    [(18,25),(42,26),(797,27)],
    [(8,26),(18,28),(797,29),(2348,16)],
    [(40,30)],
    [(18,31),(28,32),(30,33),(42,34),(788,35),(810,36),(1568,27)],
    [(8,34),(16,37),(17,38),(18,39),(30,40),(788,41),(810,42),(1568,29),(2348,19)],
    [(40,43),(796,44),(1588,45)],
    [(30,46),(42,47),(798,35),(810,48)],
    [(8,47),(17,49),(30,50),(798,41),(808,51),(810,52),(2348,22)],
    [(796,53),(1588,54)],
    [(16,55),(40,56)],
    [(16,57),(40,58),(1588,59)],
    [(40,60),(52,61),(820,62),(1600,63),(2368,64),(3132,65)],
    [],
    [(1568,66)],
    [],
    [(28,67)],
    [(16,67)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,68)],
    [(16,68)],
    [],
    [],
    [(8,69),(30,70),(788,71)],
    [],
    [],
    [(16,69)],
    [(16,70)],
    [(8,72),(788,68),(1568,67)],
    [],
    [],
    [],
    [],
    [],
    [(808,73)],
    [],
    [(28,73)],
    [(16,69)],
    [(28,74)],
    [(28,74)],
    [],
    [(40,75)],
    [(8,74),(18,75),(1568,76)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,77)],
    [(28,77)],
    [(2352,78)],
    [(820,79)],
    [(820,80),(1588,81)],
    [(40,79),(808,80)],
    [(808,81)],
    [(40,78)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x405c2c0b0a82c1a170b0302a0c038302a060681810060682c100b0382c2c170a85c0e1706830100c0b0180e06,20), pos := 0x90070900700e00c61f836e38c01c03, neg := 0x6d06290f0c4a0d32502010a0882595 }
def cuts : List Bound := [pa02940k3.c.fact,pe03800k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pe03800k3.claim) pa02940k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 (treeBlock_merge block64 block68)) (treeBlock_merge block72 (treeBlock_merge block76 block80)))))
end pe039c0k5

namespace p1304e60k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1304e60, goal := 0x100860, stock := [0x260,0x4c00,0x100420,0x200840,0x1004200,0x1300000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 15 0xc5164d218e402f005c00b40078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(796,4),(2356,5)],
    [(1576,6)],
    [(796,6)],
    []]
  sample := (0x505012140a82c3006048183005050141c140c02c2a060701430140702c1406048142a140502c120b070182a05,20), pos := 0xc11100000038ccec73312088c1e663, neg := 0x34d115dba62041182048832ca48024 }
def cuts : List Bound := [p300c60k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p300c60k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p1304e60k4

namespace p1398260k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1398260, goal := 0x110060, stock := [0x260,0x98000,0x108020,0x210040,0x1080200,0x1300000], fuel := 4
  witnesses := [], count := 7
  forest := fun i => decodeNode 3 15 0xc5164d218e402f005c00b40078 i
  links := linkRows #[[(15,0),(45,1),(46,2),(47,3)],
    [],
    [],
    [],
    [(796,4),(2356,5)],
    [(1576,6)],
    [(796,6)],
    []]
  sample := (0x78401e140485030060481830050985012100a81826060981430140a8402610078181e05048142a140c0402a05,20), pos := 0x621040000099ce26631d810c21ce39, neg := 0x149873f74a00885c0030c267029008 }
def cuts : List Bound := [p318060k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p318060k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 3 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge block0 block4)
end p1398260k4

namespace p139cc00k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x139cc00, goal := 0x110800, stock := [0x4c00,0x98000,0x108400,0x210800,0x1084000,0x1300000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x78401e14050501c100a82c26140705014100c02c30140a84026100982c1c0b0a85030100782c140b,18), pos := 0x66420000099bdd9908913102233, neg := 0x8e305b74082238403c4188cc11 }
def cuts : List Bound := [p318c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p318c00k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p139cc00k3

namespace p15056a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x15056a0, goal := 0x101020, stock := [0x2a0,0x5400,0x100420,0x401080,0x1004200,0x1500000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x505012140c0141405070500e140b0300e0c0b0141c050c050300c05030120c048142c14070300e05,18), pos := 0xcc2100000031cbf38d031c8c309, neg := 0x22b11a1da078164020984891419 }
def cuts : List Bound := [p5014a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p5014a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p15056a0k3

namespace p15a82a0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x15a82a0, goal := 0x120020, stock := [0x2a0,0xa8000,0x108020,0x420080,0x1080200,0x1500000], fuel := 3
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x78501214078443005098500e140b0440e110b01426050c0503011048441e05048142c14098440e05,18), pos := 0xcc21000002318b739d231884319, neg := 0x12b1161ea078168010a84491429 }
def cuts : List Bound := [p5280a0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p5280a0k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p15a82a0k3

namespace p1605ac0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1605ac0, goal := 0x1840, stock := [0x2c0,0x5800,0x200840,0x401080,0x1004200,0x1600000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 8 0xa13c i
  links := linkRows #[[(15,0)],
    [(40,1)],
    []]
  sample := (0xb02c2a0b0c01812060b0302a0c03830300b0a818300c048301c0b0382c1c0c0482c2c06070180e06,18), pos := 0xe643c66fcf7e0c207, neg := 0xedc10c5da8a09512000014848a9 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p1605ac0k3

namespace p16b02c0k3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x16b02c0, goal := 0x30040, stock := [0x2c0,0xb0000,0x210040,0x420080,0x1080200,0x1600000], fuel := 3
  witnesses := [], count := 2
  forest := fun i => decodeNode 2 8 0xa13c i
  links := linkRows #[[(15,0)],
    [(40,1)],
    []]
  sample := (0x38403006048182c110384412100a81826060c04412110b0402a10098402a110984430100b0180e06,18), pos := 0x18c639ce79cff18c03, neg := 0x52b59972c9820c0850010a2b101 }
def cuts : List Bound := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := noKnown
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) block0
end p16b02c0k3

namespace pbdee0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xbdee0, goal := 0x31860, stock := [0x2e0,0x5c00,0x8420,0x10840,0x21080,0x84200,0xb8000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x38302606098141c0504844261007830140c04830260b0702c0e0b078181406078141205098441c0c0782c140b0482c1c06038180e05,24), pos := 0xc00800000008b80c0447c3e30030183f078700f07, neg := 0x664aa07ce1cc801003000000030e3011245488910b }
def cuts : List Bound := [p39ce0k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p39ce0k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pbdee0k4

namespace p739ce0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x739ce0, goal := 0x131860, stock := [0xe0,0x1c00,0x38000,0x108420,0x210840,0x421080,0x700000], fuel := 6
  witnesses := [], count := 33
  forest := fun i => decodeNode 6 16 0x2170d14c5120d110711c50e024d020d0d0ac5090a090d060d440a4407440704044402040a430443040302030a4204c2044202020a4104c102011e401c401a401640 i
  links := linkRows #[[(89,0),(105,1),(113,2),(121,3)],
    [(8,4),(19,5),(41,6)],
    [(8,7),(17,8),(19,9),(41,10)],
    [(8,11),(16,12),(17,13),(41,14)],
    [(8,15),(17,16),(28,17),(29,18),(41,19),(53,20)],
    [],
    [(52,21)],
    [(18,21)],
    [],
    [(40,22),(788,23)],
    [(52,24)],
    [(16,22),(18,24)],
    [],
    [(8,25),(9,26)],
    [(788,27)],
    [],
    [],
    [(28,28),(52,29)],
    [(788,30)],
    [(16,28)],
    [(52,31)],
    [(16,29),(40,31)],
    [],
    [(8,32)],
    [(40,32)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x384414100b0302a0c038302a060b0142c100a8401e0c050300e0b078181406078142c140a8502a110782c140b0b0180e060a8140e05,24), pos := 0x180b86040459c3c020383c18040387030060e0f, neg := 0x3781caab110d1480c2406e30004a20402410881005 }
def cuts : List Bound := [p701ce0k5.c.fact,p7380e0k5.c.fact,p39ce0k4.c.fact,p318c60k4.c.fact,p5294a0k4.c.fact,p739c00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p739c00k3.claim) p5294a0k4.claim) p318c60k4.claim) p39ce0k4.claim) p7380e0k5.claim) p701ce0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 block12)) (treeBlock_merge (treeBlock_merge block16 block20) (treeBlock_merge block24 (treeBlock_merge block28 block32))))
end p739ce0k6

namespace pd6b5a0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xd6b5a0, goal := 0x921020, stock := [0x1a0,0x3400,0x68000,0x108420,0x421080,0x842100,0xd00000], fuel := 6
  witnesses := [], count := 114
  forest := fun i => decodeNode 7 19 0xc732310516208001100c51a80d350086ac50acca150142a92c4ec549d88139952702a4e068980a1301a2592c44054898a10b142001d3e06875880e18f1c01d3125859880b015166202a63e54c54a98a1501f2a026540d0a01414620272583c0747c960d31d1a628364b061940b31d1462828098500e8a01c140102988049930931412068224b03b100732a0e6281c0a83814070340c05019880298a0501e0a010170e0249b046360866c100d8201a840290805010074200884008092580d8a819958302b060540c0a41809830080725808cac10158202a0405208074100e02013040100a4b00b158162102c4004cac09950131402056040a808148101f0203a0404c080401079000e2001a4002c80 i
  links := linkRows #[[(89,0),(105,1),(113,2),(121,3)],
    [(8,4),(19,5),(29,6),(31,7),(41,8),(42,9),(43,10),(788,11),(810,12),(811,13),(1568,14),(1569,15),(1579,16),(2348,17)],
    [(8,18),(19,19),(28,20),(29,21),(41,22),(42,23),(43,24),(797,14),(811,25),(2348,26)],
    [(8,27),(19,28),(41,29),(42,30),(43,31),(797,11),(811,32),(1578,33),(2348,34)],
    [(8,35),(17,36),(29,37),(40,38),(41,39),(53,40),(54,41),(809,15),(822,42),(1590,43),(2358,44),(3128,45)],
    [(8,46),(30,47),(788,48),(1568,49)],
    [(40,50),(52,51)],
    [(18,50),(40,52),(42,53),(788,54),(810,55),(1568,56),(2348,57)],
    [(52,58)],
    [(18,51),(28,52),(30,58),(788,59),(806,60),(1568,61)],
    [(8,62),(28,63),(29,64),(38,65),(788,66),(797,67)],
    [(28,53),(808,68)],
    [(8,46),(17,54),(41,59),(42,62),(2348,69)],
    [(8,47),(17,55),(28,63),(29,68),(788,70),(797,71),(2348,72)],
    [(40,64)],
    [(8,48),(29,73),(41,61),(42,66),(810,70),(2348,74)],
    [],
    [(40,67),(808,71)],
    [(8,49),(41,57),(1568,69),(2348,74)],
    [(17,48),(1568,75)],
    [(40,76),(52,77),(1576,73)],
    [(19,78),(31,79),(788,80),(789,81),(799,82),(1568,83)],
    [(18,76),(42,84),(797,73),(1568,85),(2348,86)],
    [(18,77),(797,61)],
    [(17,66),(29,87)],
    [(28,84)],
    [(28,79),(40,87),(796,70)],
    [(8,75),(40,83),(41,86),(1577,74)],
    [(17,46),(798,88),(1568,89)],
    [(52,90),(808,54)],
    [(18,90),(797,59)],
    [(17,62),(29,91)],
    [(1576,92)],
    [(40,91),(1576,93)],
    [(8,88),(29,92),(42,94),(797,93),(2348,95)],
    [(8,89),(1577,69)],
    [],
    [(52,96)],
    [(40,97),(52,98)],
    [(42,99),(810,100),(1568,101),(1578,102),(2348,103)],
    [(28,97)],
    [(16,96),(28,98)],
    [(40,104),(808,105),(1588,102)],
    [(28,99),(40,104),(1576,106)],
    [(28,100),(40,105)],
    [(52,102),(808,106)],
    [(52,103)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(8,107),(26,108),(788,109)],
    [],
    [(40,107)],
    [],
    [(40,109)],
    [],
    [],
    [(16,107)],
    [(28,108)],
    [],
    [],
    [(8,110),(1568,111)],
    [],
    [],
    [(28,110)],
    [],
    [],
    [],
    [(28,110)],
    [],
    [(40,111)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(1568,112)],
    [],
    [],
    [(1568,112)],
    [],
    [],
    [],
    [(16,110)],
    [],
    [],
    [(28,107)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(796,113)],
    [],
    [],
    [(28,113)],
    [],
    [(796,113)],
    [],
    [(40,113)],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x40500e140b0441a11040440e110b0300e0c0b01410050905c1e1709050241107830140c078142c170385c2c1406830100c068140e05,24), pos := 0xc038700030603f070cc0c8933c040003030c00c083, neg := 0x228050986c0e678071001380003e8010010acd4025 }
def cuts : List Bound := [pd035a0k5.c.fact,pd681a0k5.c.fact,p5294a0k4.c.fact,p6b5a0k3.c.fact,pd6b400k3.c.fact,pc63180k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pc63180k3.claim) pd6b400k3.claim) p6b5a0k3.claim) p5294a0k4.claim) pd681a0k5.claim) pd035a0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block56 (treeBlock_merge block60 block64)) (treeBlock_merge (treeBlock_merge block68 block72) (treeBlock_merge block76 block80))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block84 block88) (treeBlock_merge block92 block96)) (treeBlock_merge (treeBlock_merge block100 block104) (treeBlock_merge block108 block112)))))
end pd6b5a0k6

namespace pf001efk6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf001ef, goal := 0x900062, stock := [0xf,0x1e0,0x100021,0x200042,0x400084,0x800108,0xf00000], fuel := 6
  witnesses := [], count := 124
  forest := fun i => decodeNode 7 19 0x31cf2039e4cd33b1363634c2c69818d2fb1a5d930b2c69658d2c19456620a20392cca2561e3394067280c98d98b1ab163462054c6501831b2f6355ec68be501731a2e3345c068ba501681a2d63658c6ab18d16194ac02958668ae4b15194263284b25a89881119522314440248804510042262842020864c0f99a1c3283665069880b195163142c05258078b009160112c010598a0a814146341ec6838ca0581a080340e0681a50824a08494008c6a10cd4219a040350806810078200e8401c098720d8d81b1483620066520cc78198e83314060520c0a0180f0363604c5209880119a823290463c08c74118a0203604052080a0100f02011040100a4d40c960163502c54058a40b10013350263c04c50081a8101d020240404408040106f000dc001b4001780 i
  links := linkRows #[[(47,0),(109,1),(110,2),(111,3)],
    [(8,4),(17,5),(18,6),(29,7),(53,8),(788,9),(798,10),(821,11),(1568,12),(1577,13),(1578,14),(1589,15),(2348,16),(2357,17)],
    [(8,18),(17,19),(30,20),(40,21),(41,22),(53,9),(54,23),(788,24),(797,25),(798,26),(809,27),(821,28),(1568,29),(1577,30),(1590,31),(3128,5)],
    [(8,23),(30,32),(40,33),(41,34),(53,4),(54,18),(788,35),(797,36),(798,37),(809,38),(1568,39),(1577,40),(1590,41),(3128,6),(3129,42)],
    [(18,42),(28,43),(29,44),(30,45),(52,46),(53,47),(820,48),(821,49),(1589,50),(2368,51),(2369,52),(2370,53)],
    [],
    [(52,54)],
    [(52,55)],
    [(52,56)],
    [(16,54),(28,56)],
    [],
    [(808,57)],
    [(16,55)],
    [],
    [(796,57),(1588,58)],
    [(1588,59)],
    [(1576,58)],
    [],
    [(1576,59)],
    [],
    [(40,60)],
    [(1576,61)],
    [(8,62),(17,63),(18,64),(30,65),(41,66),(788,67),(797,61),(810,68),(1568,69),(2348,54)],
    [(16,60)],
    [],
    [(28,62)],
    [(40,63),(808,70)],
    [(40,64),(808,71)],
    [(796,70),(820,72)],
    [(40,66),(808,72)],
    [(28,67)],
    [(40,61),(796,71),(2352,73)],
    [(28,68)],
    [(16,74),(1576,75)],
    [(8,76),(17,77),(18,78),(788,79),(797,75),(810,80),(1568,81),(2348,55),(2349,82)],
    [],
    [(28,76)],
    [(40,77),(808,83)],
    [(16,74),(40,78),(808,84)],
    [(796,83)],
    [(28,79)],
    [(40,75),(796,84)],
    [(28,80),(2348,85)],
    [(52,82),(820,86),(2368,85)],
    [(41,87),(809,88),(1588,89),(1589,90),(1590,91)],
    [(52,92),(2368,93)],
    [(52,94),(820,95),(1588,96),(2368,97)],
    [(41,86),(809,96),(1588,98),(1589,99),(1590,100)],
    [(28,92),(2368,101)],
    [(18,94),(42,102),(1588,103),(1589,104),(1590,105)],
    [(16,82),(28,87),(52,86),(2368,106)],
    [(28,95),(52,96),(2368,107),(3132,108)],
    [(18,85),(28,89),(29,93),(30,97),(40,98),(41,101),(808,103),(809,106),(1577,107)],
    [(28,90),(52,99),(820,104)],
    [(28,91),(40,100),(808,105)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,109)],
    [(28,110)],
    [(16,110)],
    [],
    [],
    [(28,110)],
    [],
    [(1568,111)],
    [],
    [(1588,111)],
    [],
    [(28,110)],
    [(40,111),(808,112)],
    [(1588,112)],
    [(1588,113)],
    [(1588,114),(2352,115)],
    [(29,113),(797,114)],
    [],
    [],
    [(1588,116)],
    [(40,116)],
    [(1588,117)],
    [(1588,118),(2352,115)],
    [(1588,119)],
    [(40,117),(808,118),(1576,119)],
    [(29,112),(797,119),(1574,120)],
    [],
    [],
    [(28,116)],
    [(820,121)],
    [(18,117),(30,121)],
    [],
    [],
    [(16,111),(28,113),(40,112)],
    [(28,118),(40,119)],
    [(28,115)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,122),(796,123)],
    [],
    [],
    []]
  sample := (0x401404050185c00140181800060181400050a80410010380404010b05c2a170385c2c140a8502c060381804060a8140e05018040001,24), pos := 0x300f80200e000000000cf073d3018ccf007c00f003, neg := 0x8dc8aa4002403b740084881500018062247f1013 }
def cuts : List Bound := [pb0016bk5.c.fact,p7000e7k4.c.fact,pd001adk3.c.fact,pe001cek3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown pe001cek3.claim) pd001adk3.claim) p7000e7k4.claim) pb0016bk5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120)))))
end pf001efk6

namespace pf03c0fk6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf03c0f, goal := 0x901802, stock := [0xf,0x3c00,0x100401,0x200802,0x401004,0x802008,0xf00000], fuel := 6
  witnesses := [], count := 114
  forest := fun i => decodeNode 7 19 0x730b105d328b80113c072498a373285ec68ad8d1518e283284ec68998812994a53144a024958a120082492c42c6878ca8e9941d01a3a65470068e1949b31436c6868c70d1941962930c4060c50c0151801e3003860ca89995123142263a40c508009100112001041880798e8f3141e0543c0787b100a62812c68224b0398e873140e03a1d88433100631f0c6281807c30098692c0ac54158a42b100532a0a03c164d424960463508c54118a423100432a0863c100a820140401e0925a0d8ac1b1483620066560cc7c198f0331d066280c07c18098301206c560988011958231f0463c08c74118a0202a040240a4b00b158162a02c520588009958131f02054040a008090105b000b400164000d80 i
  links := linkRows #[[(27,0),(89,1),(90,2),(91,3)],
    [(18,4),(40,5),(42,6),(799,7),(811,8),(1568,9),(1577,10),(1578,11),(1579,12),(2348,13)],
    [(18,14),(42,15),(788,16),(797,17),(798,18),(799,19),(811,20),(1568,21),(1579,22)],
    [(8,15),(18,23),(19,24),(31,25),(788,26),(797,27),(798,28),(799,29),(811,30),(1568,31),(1577,32),(1579,33),(2348,4),(2349,34)],
    [(18,34),(30,35),(40,36),(42,37),(798,38),(810,39),(1568,40),(1577,41),(1578,42),(1589,43),(2348,44),(2357,45)],
    [(30,46),(810,47),(1568,48),(1577,49),(1578,50),(2348,51)],
    [(19,52),(31,53),(788,54),(799,55),(1568,56),(1569,57)],
    [(29,58),(41,47),(788,59),(797,60),(2348,61)],
    [(16,46),(52,52),(1588,62)],
    [(40,58),(52,47),(1576,63)],
    [(18,48),(28,54),(30,59),(1568,64)],
    [(18,49),(797,62)],
    [(18,50),(797,63)],
    [(40,60)],
    [(18,51),(1568,64)],
    [(30,65),(42,66),(788,67),(797,68),(1568,69)],
    [(8,70),(17,71),(18,72),(788,73),(797,74)],
    [(42,70),(788,75)],
    [(42,71),(810,76)],
    [(42,72),(810,77)],
    [(16,65)],
    [(16,66),(796,76)],
    [(18,69),(42,73),(788,75)],
    [(40,74),(796,77)],
    [(28,78),(30,79),(42,80),(788,81),(1568,82),(1577,83),(2348,46)],
    [(808,84)],
    [(796,85),(1588,86)],
    [(8,70),(788,87),(809,88),(2348,48)],
    [(8,71),(16,78),(17,84),(26,89),(810,90),(2348,49)],
    [(8,72),(17,85),(26,91),(808,92),(810,93),(2348,50)],
    [(16,79),(1588,94)],
    [(16,80),(796,90)],
    [(8,73),(18,82),(788,87),(2348,51)],
    [(8,74),(18,83),(29,86),(788,88),(796,92),(797,94),(2348,95)],
    [(796,93)],
    [],
    [(16,96),(1576,97)],
    [(18,98),(788,99),(797,97),(809,100),(1568,101)],
    [(1588,102)],
    [(16,96),(40,98),(808,103)],
    [(796,104)],
    [(28,99)],
    [(40,97),(796,103),(1588,105)],
    [(796,104),(1588,106)],
    [(40,100),(1576,105)],
    [],
    [(40,102),(1576,106)],
    [(808,107)],
    [],
    [],
    [(28,107)],
    [],
    [],
    [],
    [],
    [(788,108)],
    [],
    [(788,108)],
    [],
    [],
    [],
    [],
    [],
    [(16,107)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,109)],
    [],
    [(16,109)],
    [],
    [],
    [(28,109)],
    [(8,110),(1568,107)],
    [],
    [],
    [(16,110)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(808,111)],
    [(8,109),(14,111),(1568,112)],
    [],
    [],
    [(1576,112)],
    [(28,113)],
    [(16,113)],
    [(28,113)],
    [],
    [],
    [],
    [],
    [(28,113)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x10502c0c0a830040c0002c14010185c001405030000c0682c040b0a8041a01010042c170a85c2c140a8501a0c0502c060b018040001,24), pos := 0x8301e002018070c0100c3e0f81006078f01c040e03, neg := 0x6009e0022416d013402008a00dc00904a4189b5207 }
def cuts : List Bound := [p701c07k5.c.fact,pe0380ek5.c.fact,pf03c00k4.c.fact,pb02c0bk3.c.fact,pd0340dk3.c.fact,pf0000fk3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pf0000fk3.claim) pd0340dk3.claim) pb02c0bk3.claim) pf03c00k4.claim) pe0380ek5.claim) p701c07k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge block28 (treeBlock_merge block32 block36)) (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 block52)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block56 (treeBlock_merge block60 block64)) (treeBlock_merge (treeBlock_merge block68 block72) (treeBlock_merge block76 block80))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block84 block88) (treeBlock_merge block92 block96)) (treeBlock_merge (treeBlock_merge block100 block104) (treeBlock_merge block108 block112)))))
end pf03c0fk6

namespace pf03de0k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf03de0, goal := 0x901860, stock := [0x1e0,0x3c00,0x100420,0x200840,0x401080,0x802100,0xf00000], fuel := 7
  witnesses := [], count := 442
  forest := fun i => decodeNode 9 21 0x18c367261ad030d499a6964c3446797e634bcb1b5e2502e2c8171634b731b5b70f2d92816c640b63205a98d2d0c6d67034b2b2058d902c402162934af81a5780a6bac695a334ac496531882986554c328a599a5240d28ac514092c9fb154fc0467e0113f6349e9944d98a26125929634943144798a2386291300889c9640588202650f631d79b103ac021d6068d5028678143000a17a054b001c56ca02a650951898a694c534a12965014ac84a564052e20290d0149880a334051e2628a53144680a294250ca028590942c80a133550ca6280c71412849f6424fb2027cd013e0509f94c4f18e2781013d8809d0354e80e2740453a0209dc404e4a027004138c809b0344d81426f0e130c6c986344bc9a25b0e12b26c959404a1a02524b126c6c936344999b24c0d92605493340494a0244d0122050919364831b240c7520628900364801a2425011e0688f6344649a22d8d1140688a92c4431b220cd91006c8803443c9b2158d90a628850364280e2130e1032587fc403f19a1fa4d8fb2687d3143e8149f64d0f72587a0363d3159e5884f2c40799343bc9b1d40d8eac547402b3a0041d30e0e2c406f940371941b98d8da6286d01d3680e1b70e0d925a6b92c358159ad8d0d406c69c383431a19cca0ccc6c6503632e1c189880c12805f3282fc961798d8bcc685e01d2f31a171880b606c5b32b2d18a968c50b4038596342bb1b1540d8aac56546202a1951530e0a26284f6402718e13a4b09a66c4d011268081370e0972584b92d254961280ac94668490362461c11a4b08c6684502a22014110cd88606c4302a2119a0fcd007c0803b92c1d01a8e8074740223a0081d0140e0c506e06a370291b80e8dc0206e080360281b0200d40a06b87033335189a00c00a0600682f01c171948a8c505203a29013148040a4cd0500502892c1219408cca442668200401001487c0a03e0681e01d0e98e86a4b032056190110c804064ca03008018f4c0a6270531302929c1494c0a326050d0428680143340a194050c7428638140410a0200500d428068140280a00e053108272841394009b2104cd0826680130350981a04c0a42603a1301c0980884f1082528412642091a10481082406a120340901484807424038120110900404b10823880113350899a04407422038119360801b8400a420050109360781b83c0d81e0220f0100780403e5081d2800e329071940380741c0380e63606b1a0340dc1a03a0d6360601b8300d8180220c008064a102e500166520b3280581a82c0d016c6c0a0370500e828070140120a6360481b8240d812052090280480402590810c800831d0418e0200d41006808c390399b01ccd00e06e0701103e1c818cd80c06e06036030148180200c6820533502994814c740a628050410281a8140d00a0520501d0280e0140480a022050080299a810c500803a040130200901004408010043290198a00c07406038030130180900c04406010033290118a808c500406a0201301009008044040100231d0098a0040d4020680101300809004044020100107f0003f0001f4000f60007a0003c8001dc000ec00075000378001b8000da0005f0002f0001740007e0003b0001b8000bc0003e00 i
  links := linkRows #[[(31,0),(47,1),(55,2),(59,3),(63,4),(93,5),(94,6),(95,7),(109,8),(110,9),(111,10),(117,11),(118,12),(119,13),(121,14),(122,15),(123,16),(125,17),(126,18),(127,19)],
    [(8,20),(17,21),(18,22),(19,23),(52,24),(53,25),(788,26),(797,27)],
    [(8,28),(17,29),(18,30),(19,31),(53,32),(788,33),(789,34),(809,35)],
    [(8,36),(17,37),(18,38),(19,39),(28,40),(29,41),(788,42),(809,43)],
    [(8,44),(17,45),(18,46),(19,47),(29,48),(788,49),(821,50)],
    [(8,51),(17,52),(18,53),(28,54),(29,55),(41,56),(52,57),(53,58),(65,59),(788,60),(797,61),(809,62),(821,63),(833,64)],
    [(8,65),(41,66),(53,26),(54,67),(55,68),(822,69),(3128,21),(3129,70)],
    [(8,67),(17,71),(53,20),(54,65),(55,72),(820,73),(822,74),(3128,22),(3129,75)],
    [(8,72),(17,70),(18,75),(52,76),(53,77),(788,68),(796,78),(797,79),(1600,80),(1602,81),(3908,23)],
    [(8,82),(40,83),(41,84),(53,33),(54,85),(55,86),(1590,87),(3128,29)],
    [(8,85),(9,88),(28,89),(29,90),(53,28),(54,82),(55,91),(1590,92),(3128,30)],
    [(8,91),(52,93),(53,94),(65,34),(66,88),(788,86),(808,95),(809,96),(2368,97),(2370,98),(3908,31)],
    [(8,99),(17,100),(53,42),(54,101),(55,102),(1590,103),(3128,37)],
    [(8,101),(29,104),(53,36),(54,99),(55,105),(1588,106),(1590,107),(3128,38)],
    [(8,105),(28,108),(29,109),(788,102),(808,110),(809,111),(2368,112),(2370,113),(3908,39)],
    [(8,114),(16,115),(17,116),(53,49),(54,117),(55,118),(2358,119),(3128,45)],
    [(8,117),(40,120),(41,121),(53,44),(54,114),(55,122),(2358,123),(3128,46)],
    [(8,122),(28,124),(29,125),(788,118),(820,126),(821,127),(3136,128),(3138,129),(3908,47)],
    [(8,130),(17,131),(28,132),(29,133),(41,134),(52,135),(53,136),(65,60),(66,137),(834,138),(1602,139),(2370,140),(3138,141),(3908,52)],
    [(8,137),(17,142),(28,143),(29,144),(41,145),(52,146),(53,147),(65,51),(66,130),(832,148),(834,149),(1602,150),(2368,151),(2370,152),(3138,153),(3908,53)],
    [(28,154),(40,155),(52,156),(53,157),(64,158),(65,159),(796,160),(797,161),(808,162),(820,163),(832,164),(833,165),(1612,166),(2380,167),(2382,168),(3148,169),(3150,170),(3916,171)],
    [],
    [],
    [],
    [(64,172),(808,173)],
    [(8,174),(17,175),(43,176),(2348,177)],
    [(18,172),(797,178)],
    [(40,174)],
    [(17,173),(52,175),(53,178)],
    [(29,179)],
    [(52,180)],
    [(40,181),(41,182)],
    [(64,183),(820,184)],
    [(16,180),(18,183),(809,185)],
    [],
    [(808,186)],
    [(8,179),(16,181),(17,184),(18,182),(53,185),(788,186),(2348,187)],
    [],
    [],
    [],
    [(40,188),(820,189)],
    [(8,190),(19,191),(29,192),(788,193)],
    [(18,188),(809,194)],
    [(16,190)],
    [(17,189),(28,192),(29,194)],
    [],
    [(28,195)],
    [(52,196)],
    [(40,197),(832,198)],
    [(16,195),(18,197),(821,199)],
    [],
    [(16,196),(17,198),(29,199),(3128,200)],
    [],
    [(40,201),(64,202)],
    [(40,203),(64,204)],
    [(8,205),(29,206),(41,207),(53,208),(788,209)],
    [(40,210)],
    [(16,201),(28,210)],
    [(8,211),(17,212),(29,213),(53,214),(2348,215)],
    [(64,216)],
    [(16,202),(52,216)],
    [(16,205),(40,211)],
    [(52,212),(832,217)],
    [(16,203),(28,206),(52,213),(820,218)],
    [(28,207),(808,218)],
    [(16,204),(28,208),(52,214),(796,217)],
    [(42,219)],
    [(52,174),(54,220),(822,221)],
    [(40,222),(42,223)],
    [(40,220),(820,224)],
    [(8,219),(29,221),(40,222),(41,224),(42,223),(2348,225),(3128,226)],
    [(1600,225)],
    [(54,227)],
    [(16,227),(820,228)],
    [(8,222),(43,229),(2348,230),(2349,231)],
    [(8,223),(41,228),(42,219),(2348,232),(3128,233)],
    [(1600,232)],
    [(8,220),(16,234),(17,235),(822,236),(2348,237),(3128,172)],
    [(796,238),(1600,239)],
    [(8,227),(40,234),(41,238),(788,240),(3128,173)],
    [(52,235)],
    [(8,228),(17,225),(18,232),(41,239),(788,224),(3128,241)],
    [(40,236)],
    [],
    [(810,242),(1568,243),(1579,244),(2348,180)],
    [(54,245),(1590,246)],
    [],
    [(40,245),(1588,247)],
    [(28,242),(29,246),(41,247)],
    [(28,248)],
    [(788,249),(789,250),(811,251),(2348,181)],
    [(8,248),(53,179),(54,252),(1568,253),(3128,182)],
    [(28,252),(1588,254)],
    [(41,254)],
    [(8,245),(29,255),(1588,256),(1590,257),(2348,258),(3128,183)],
    [(808,259),(2368,260)],
    [(8,252),(41,259),(53,186),(54,248),(1568,261),(3128,184)],
    [(52,255)],
    [(8,254),(40,256),(41,260),(788,247),(3128,262)],
    [(40,257)],
    [],
    [(52,190),(54,263),(1590,264)],
    [(808,265)],
    [(16,263),(1588,266)],
    [(17,264),(40,265),(41,266),(3128,267)],
    [(54,268)],
    [(28,268),(1588,269)],
    [(8,265),(43,270),(2348,271),(2349,272)],
    [(41,269),(3128,273)],
    [(8,263),(28,274),(29,275),(788,276),(1590,277),(3128,188)],
    [(808,278),(2368,279)],
    [(8,268),(16,274),(17,278),(1568,280),(3128,189)],
    [(28,275)],
    [(8,269),(29,279),(788,266),(3128,281)],
    [(28,277)],
    [],
    [(8,282),(43,283),(1578,284),(2348,195)],
    [(54,285),(2358,286)],
    [],
    [(16,285),(2356,287)],
    [(16,284),(17,286),(41,287)],
    [(1568,288),(1569,289),(1579,290),(2348,196)],
    [(54,291),(2348,292)],
    [(40,291),(2356,293)],
    [(41,293)],
    [(8,285),(41,294),(788,295),(2356,296),(2358,297),(3128,197)],
    [(820,298),(3136,299)],
    [(8,291),(17,298),(2348,300),(3128,198)],
    [(28,294)],
    [(8,293),(28,296),(29,299),(788,287),(3128,301)],
    [(28,297)],
    [],
    [(28,302),(64,205)],
    [(54,303),(788,304),(1590,305),(2358,306),(3128,201)],
    [(16,302)],
    [(52,307),(64,211)],
    [(54,308),(822,309),(1590,310),(2348,311),(3128,202)],
    [(40,307)],
    [(52,312),(1588,313)],
    [(16,303),(40,308),(52,312),(2356,314)],
    [(40,309),(1588,315)],
    [(28,305),(40,310),(52,313),(1588,315)],
    [(28,306),(820,314)],
    [(52,316),(2368,317)],
    [(52,318),(54,319),(788,320),(797,321),(1590,322),(2358,323),(3128,203)],
    [(40,324),(832,325),(2368,326)],
    [(28,324),(832,327)],
    [(42,328),(54,329),(822,330),(1588,331),(1590,332),(2348,333),(3128,204)],
    [(16,316),(832,334),(2368,335)],
    [(8,312),(16,318),(17,325),(29,327),(41,334),(2358,336),(3128,337)],
    [(16,319),(40,329),(2356,338)],
    [(40,330),(1588,339)],
    [(8,313),(17,317),(29,326),(40,331),(41,335),(1590,340),(3128,341)],
    [(28,322),(40,332),(1588,339)],
    [(28,323),(820,338)],
    [(40,342),(52,343),(1600,344)],
    [(16,345),(2368,346),(3136,347)],
    [(16,348),(17,349),(28,350),(53,351),(3136,352)],
    [(64,353),(796,354),(2380,355)],
    [(40,356),(832,357),(1600,358),(1602,359),(2370,360)],
    [(52,353),(796,361),(2380,362)],
    [(28,345),(40,348),(41,354),(53,361),(821,363),(1600,364),(1602,365),(2368,366),(2370,367)],
    [(52,349),(832,368),(2380,369),(3148,370)],
    [(40,350),(832,371),(3136,372)],
    [(16,342),(52,356),(832,373),(3136,374)],
    [(16,343),(1600,375),(1602,376),(2368,377),(2370,378)],
    [(52,351),(796,368),(2380,379),(3148,380)],
    [(52,357),(796,371),(808,373)],
    [(28,344),(41,355),(52,358),(53,362),(796,364),(797,369),(820,375),(821,379),(2370,381)],
    [(52,359),(796,365),(820,376),(2368,382)],
    [(40,346),(796,366),(797,370),(820,377),(821,380)],
    [(52,360),(796,367),(820,378),(2368,382)],
    [(40,347),(52,352),(808,372),(820,374)],
    [(28,383)],
    [(52,383)],
    [],
    [(42,384)],
    [(16,384)],
    [],
    [(16,383)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(40,385)],
    [(28,385)],
    [],
    [(40,386)],
    [(18,386)],
    [],
    [(16,385)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(40,387)],
    [(28,387)],
    [],
    [],
    [],
    [],
    [(52,388)],
    [],
    [(16,388)],
    [],
    [],
    [(40,388)],
    [(16,387)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(8,389),(1568,390),(2348,383)],
    [],
    [],
    [(16,390)],
    [],
    [],
    [(28,389)],
    [],
    [(797,391)],
    [],
    [(808,391)],
    [(808,392)],
    [(40,392)],
    [(28,392)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(8,392),(1568,393),(2348,394)],
    [],
    [(1588,393)],
    [],
    [],
    [],
    [(52,394)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(8,395),(788,396),(2348,385)],
    [],
    [(16,395)],
    [],
    [],
    [],
    [(16,396)],
    [],
    [],
    [(1576,397)],
    [(29,397)],
    [(1576,398)],
    [(40,398)],
    [(16,398)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(1588,399)],
    [(8,398),(788,399),(2348,400)],
    [],
    [],
    [],
    [],
    [(40,400)],
    [],
    [(1576,401)],
    [],
    [],
    [(40,401)],
    [],
    [],
    [(808,402)],
    [(808,402)],
    [],
    [],
    [],
    [(16,401)],
    [(28,402)],
    [(1588,403)],
    [(40,403)],
    [(8,404),(17,405),(1578,406),(2348,407)],
    [(1576,408)],
    [(52,404)],
    [(52,405)],
    [],
    [(40,408)],
    [(52,409)],
    [(28,409)],
    [],
    [(16,409)],
    [(820,410)],
    [],
    [(808,411)],
    [(30,410),(810,412),(1568,413),(2348,414)],
    [(808,411)],
    [(1588,413)],
    [],
    [(16,403)],
    [(16,406)],
    [(796,407)],
    [(16,408)],
    [(28,411)],
    [(28,412)],
    [(820,414)],
    [],
    [(820,415)],
    [(40,415)],
    [(1588,416)],
    [(16,416)],
    [],
    [(41,417)],
    [(52,418)],
    [(2356,419)],
    [(16,418)],
    [(28,419)],
    [(16,420),(1600,421)],
    [(52,420),(1600,422)],
    [(52,421),(796,422)],
    [(52,423)],
    [(28,423)],
    [(1590,424)],
    [(1588,425)],
    [(1588,425)],
    [(40,420),(1600,426)],
    [(40,421),(796,426)],
    [(40,417),(1600,427),(2368,428),(3132,429)],
    [(29,422),(41,426),(809,427),(1590,430)],
    [(1588,431)],
    [(28,416),(809,428)],
    [(1588,431)],
    [(40,418),(1600,432),(2368,433)],
    [(820,432)],
    [(820,433)],
    [],
    [(40,419)],
    [(40,423)],
    [],
    [(16,415),(1590,434)],
    [(1588,435)],
    [],
    [(1588,435)],
    [(796,432)],
    [(796,433)],
    [(40,424),(796,430),(808,434),(828,436)],
    [(40,425),(796,431),(808,435)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(2352,437)],
    [],
    [],
    [(820,438)],
    [(16,438)],
    [(40,438)],
    [],
    [(48,439)],
    [],
    [(28,438)],
    [],
    [(2352,440)],
    [(40,437)],
    [],
    [],
    [],
    [],
    [(1584,441)],
    [],
    [(40,439)],
    [],
    [],
    [],
    [],
    []]
  sample := (0x38302a060681810060b0141005050301a0b0402c0e0b050182c170a85c0e170b0502a1406830100c0502c2c06038182a05068140e05,24), pos := 0x1f00001c008200c071e0380c030783c0e07c201f, neg := 0x481b143580c28856194009040220202320a294c449 }
def cuts : List Bound := [p701ce0k5.c.fact,pb02d60k5.c.fact,pd035a0k5.c.fact,pe039c0k5.c.fact,p1ce0k3.c.fact,p300c60k3.c.fact,p701c00k3.c.fact,pb00160k3.c.fact,pb02c00k3.c.fact,pd03400k3.c.fact,pe03800k3.c.fact,p14a0k2.c.fact,pa00140k2.c.fact,pc03000k2.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pc03000k2.claim) pa00140k2.claim) p14a0k2.claim) pe03800k3.claim) pd03400k3.claim) pb02c00k3.claim) pb00160k3.claim) p701c00k3.claim) p300c60k3.claim) p1ce0k3.claim) pe039c0k5.claim) pd035a0k5.claim) pb02d60k5.claim) p701ce0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block216 : treeBlock 216 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block220 : treeBlock 220 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block224 : treeBlock 224 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228 : treeBlock 228 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block232 : treeBlock 232 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block236 : treeBlock 236 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block240 : treeBlock 240 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block244 : treeBlock 244 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block248 : treeBlock 248 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block252 : treeBlock 252 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block256 : treeBlock 256 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block260 : treeBlock 260 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block264 : treeBlock 264 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block268 : treeBlock 268 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block272 : treeBlock 272 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block276 : treeBlock 276 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block280 : treeBlock 280 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block284 : treeBlock 284 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block288 : treeBlock 288 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block292 : treeBlock 292 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block296 : treeBlock 296 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block300 : treeBlock 300 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block304 : treeBlock 304 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block308 : treeBlock 308 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block312 : treeBlock 312 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block316 : treeBlock 316 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block320 : treeBlock 320 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block324 : treeBlock 324 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block328 : treeBlock 328 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block332 : treeBlock 332 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block336 : treeBlock 336 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block340 : treeBlock 340 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block344 : treeBlock 344 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block348 : treeBlock 348 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block352 : treeBlock 352 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block356 : treeBlock 356 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block360 : treeBlock 360 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block364 : treeBlock 364 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block368 : treeBlock 368 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block372 : treeBlock 372 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block376 : treeBlock 376 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block380 : treeBlock 380 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block384 : treeBlock 384 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block388 : treeBlock 388 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block392 : treeBlock 392 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block396 : treeBlock 396 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block400 : treeBlock 400 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block404 : treeBlock 404 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block408 : treeBlock 408 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block412 : treeBlock 412 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block416 : treeBlock 416 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block420 : treeBlock 420 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block424 : treeBlock 424 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block428 : treeBlock 428 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block432 : treeBlock 432 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block436 : treeBlock 436 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block440 : treeBlock 440 2 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge block12 (treeBlock_merge block16 block20))) (treeBlock_merge (treeBlock_merge block24 (treeBlock_merge block28 block32)) (treeBlock_merge (treeBlock_merge block36 block40) (treeBlock_merge block44 block48)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block52 (treeBlock_merge block56 block60)) (treeBlock_merge (treeBlock_merge block64 block68) (treeBlock_merge block72 block76))) (treeBlock_merge (treeBlock_merge block80 (treeBlock_merge block84 block88)) (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block108 (treeBlock_merge block112 block116)) (treeBlock_merge (treeBlock_merge block120 block124) (treeBlock_merge block128 block132))) (treeBlock_merge (treeBlock_merge block136 (treeBlock_merge block140 block144)) (treeBlock_merge (treeBlock_merge block148 block152) (treeBlock_merge block156 block160)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block164 (treeBlock_merge block168 block172)) (treeBlock_merge (treeBlock_merge block176 block180) (treeBlock_merge block184 block188))) (treeBlock_merge (treeBlock_merge block192 (treeBlock_merge block196 block200)) (treeBlock_merge (treeBlock_merge block204 block208) (treeBlock_merge block212 block216)))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block220 (treeBlock_merge block224 block228)) (treeBlock_merge (treeBlock_merge block232 block236) (treeBlock_merge block240 block244))) (treeBlock_merge (treeBlock_merge block248 (treeBlock_merge block252 block256)) (treeBlock_merge (treeBlock_merge block260 block264) (treeBlock_merge block268 block272)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block276 (treeBlock_merge block280 block284)) (treeBlock_merge (treeBlock_merge block288 block292) (treeBlock_merge block296 block300))) (treeBlock_merge (treeBlock_merge block304 (treeBlock_merge block308 block312)) (treeBlock_merge (treeBlock_merge block316 block320) (treeBlock_merge block324 block328))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block332 (treeBlock_merge block336 block340)) (treeBlock_merge (treeBlock_merge block344 block348) (treeBlock_merge block352 block356))) (treeBlock_merge (treeBlock_merge block360 (treeBlock_merge block364 block368)) (treeBlock_merge (treeBlock_merge block372 block376) (treeBlock_merge block380 block384)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block388 (treeBlock_merge block392 block396)) (treeBlock_merge (treeBlock_merge block400 block404) (treeBlock_merge block408 block412))) (treeBlock_merge (treeBlock_merge block416 (treeBlock_merge block420 block424)) (treeBlock_merge (treeBlock_merge block428 block432) (treeBlock_merge block436 block440)))))))
end pf03de0k7

namespace p139ce60k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x139ce60, goal := 0x110860, stock := [0x260,0x4c00,0x98000,0x108420,0x210840,0x1084200,0x1300000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x7050141004840300b0a8182606098141c050c0502a1009840260b0702c1e06050181e05048142a140c0401e0b0502c120b070182a05,24), pos := 0x8080400000007c7e3e8381c160602010181c0f0783, neg := 0x18c061b7b8a6084041400718063510c10a0a200084 }
def cuts : List Bound := [p1304e60k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p1304e60k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p139ce60k4

namespace p15ad6a0k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x15ad6a0, goal := 0x121020, stock := [0x2a0,0x5400,0xa8000,0x108420,0x421080,0x1084200,0x1500000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x50142614070500e140b0440e110b0300e0c0b01426050701430140c04412110c0301e0c05030120c0781412050b0502611070300e05,24), pos := 0x7010080000000f0fc6f0f0390c0c040303c280e031, neg := 0xa9a08607e561f80098001a0404124a02082150451 }
def cuts : List Bound := [p5294a0k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown noKnown p5294a0k4.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p15ad6a0k4

namespace p1705ee0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1705ee0, goal := 0x101860, stock := [0x2e0,0x5c00,0x100420,0x200840,0x401080,0x1004200,0x1700000], fuel := 6
  witnesses := [], count := 124
  forest := fun i => decodeNode 7 19 0x328f2021e64d34992e3628c4c55824d2fb1a5f634bac5360ca6c00e5293482020e8ca1bc9a3493665880c6501899831c4061280c31017ca02f9365d268b98d9731aae6345cc52ba501698e2d93558c6ab00496008ac01059258a98a95314296344f268940912c9a24328492688cca11b1a2293442650864d103141e32834650658a0b8081563420c683f100618e0c92c12c4024c78498e89314120222402448040963410650231082620049420928212500249a8431e0863a10c70201a840340926c0e4d01b1b0362906c400ccd419948331e0663a0cc50180f030110726c098d81314826200465208c78118e823140406c080a4100f020080526a064b00b1a8162a02c5205880098e8131502628040d4081a0101e020240404408040105f000bc00174000f80 i
  links := linkRows #[[(31,0),(93,1),(94,2),(95,3)],
    [(8,4),(17,5),(18,6),(30,7),(52,8),(53,9),(788,10),(789,11),(797,12),(1568,13),(1577,14),(1578,15),(1589,16),(2348,17),(2357,18)],
    [(8,19),(30,20),(41,21),(53,10),(54,22),(788,23),(797,24),(798,25),(809,26),(1568,27),(1577,28),(1590,29),(2358,30),(3128,5)],
    [(8,22),(17,31),(30,32),(53,4),(54,19),(788,33),(797,34),(798,35),(809,36),(821,37),(1568,38),(1577,39),(1590,40),(2356,41),(2358,42),(3128,6)],
    [(52,43),(53,44),(65,11),(796,45),(797,46),(798,47),(2357,48),(2368,49),(2369,50),(2370,51),(3136,52),(3138,53)],
    [],
    [],
    [],
    [(808,54),(1588,55)],
    [(8,56),(9,57),(17,58),(788,59),(797,60),(798,61),(809,55),(1568,62),(2348,63)],
    [],
    [(40,56)],
    [(52,57),(796,64),(3136,65)],
    [(52,58),(788,64)],
    [(40,59)],
    [(28,54),(52,60),(1588,66)],
    [(52,61),(1588,67)],
    [(52,55),(1576,66)],
    [(40,62)],
    [(1576,67)],
    [],
    [(16,68)],
    [(52,56)],
    [(1576,69)],
    [],
    [(808,70)],
    [(16,68),(808,71)],
    [(796,70)],
    [],
    [(796,71)],
    [(1576,72)],
    [(40,69),(1576,72)],
    [(2356,73)],
    [(808,74),(2356,75)],
    [(1588,76)],
    [(808,77),(2356,78)],
    [(808,79),(2356,80)],
    [(36,81),(796,77),(2356,82)],
    [(2356,82)],
    [(1588,83)],
    [(28,74),(796,79)],
    [(1576,84)],
    [(8,69),(17,73),(30,75),(788,76),(797,78),(798,80),(809,82),(1568,83),(1578,85),(2348,86)],
    [(1576,84)],
    [(16,87),(17,88),(18,89),(1589,90),(2357,91)],
    [(64,57),(796,92),(2368,93),(3136,65)],
    [(40,87),(41,92),(53,64),(1577,94),(1588,95),(1589,96),(1590,97),(2356,98),(2358,99)],
    [(52,88),(2368,100),(3136,101)],
    [(52,89),(2368,102),(3136,103)],
    [(796,94),(816,104),(2368,105),(3136,106)],
    [(41,93),(796,95),(797,100),(798,102),(2358,107)],
    [(52,90),(796,96),(2356,105),(3136,106)],
    [(796,97),(2356,108)],
    [(53,65),(796,98),(797,101),(798,103),(2357,106)],
    [(796,99),(2356,108)],
    [(808,109)],
    [(796,109)],
    [],
    [(16,110)],
    [(8,110)],
    [],
    [(808,109)],
    [],
    [],
    [],
    [(40,110),(2356,111)],
    [(796,111)],
    [(40,109)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,112)],
    [],
    [],
    [],
    [],
    [],
    [(809,113),(1577,114)],
    [],
    [],
    [(16,113)],
    [(16,114)],
    [(52,110),(1588,115),(2356,111)],
    [(796,115)],
    [(1588,116),(2356,117)],
    [(29,115),(1578,118)],
    [(40,113),(1576,116),(2356,117)],
    [(1576,119)],
    [(41,111),(805,120),(1577,117)],
    [(1576,119)],
    [],
    [],
    [],
    [],
    [(2356,121)],
    [(796,116),(804,121)],
    [(796,117)],
    [(796,118),(816,121)],
    [(796,119)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,122),(808,123)],
    [],
    [],
    []]
  sample := (0xa8300e0c0c02c2a060b0141c050c050300c05030120c0702c0e0b0501812050b0502a1407030140b0482c2c06070180e060a8140e05,24), pos := 0x20300000000c1c08030387c0e0703e1f0e01c0c1f, neg := 0xbb03122764a848121590010200884004a8c8405425 }
def cuts : List Bound := [p701ce0k5.c.fact,p1304e60k4.c.fact,p15056a0k3.c.fact,p1605ac0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p1605ac0k3.claim) p15056a0k3.claim) p1304e60k4.claim) p701ce0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120)))))
end p1705ee0k6

namespace p17b82e0k6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x17b82e0, goal := 0x130060, stock := [0x2e0,0xb8000,0x108020,0x210040,0x420080,0x1080200,0x1700000], fuel := 6
  witnesses := [], count := 124
  forest := fun i => decodeNode 7 19 0x328f2021e64d34992e3628c4c55824d2fb1a5f634bac5360ca6c00e5293482020e8ca1bc9a3493665880c6501899831c4061280c31017ca02f9365d268b98d9731aae6345cc52ba501698e2d93558c6ab00496008ac01059258a98a95314296344f268940912c9a24328492688cca11b1a2293442650864d103141e32834650658a0b8081563420c683f100618e0c92c12c4024c78498e89314120222402448040963410650231082620049420928212500249a8431e0863a10c70201a840340926c0e4d01b1b0362906c400ccd419948331e0663a0cc50180f030110726c098d81314826200465208c78118e823140406c080a4100f020080526a064b00b1a8162a02c5205880098e8131502628040d4081a0101e020240404408040105f000bc00174000f80 i
  links := linkRows #[[(31,0),(93,1),(94,2),(95,3)],
    [(8,4),(17,5),(18,6),(30,7),(52,8),(53,9),(788,10),(789,11),(797,12),(1568,13),(1577,14),(1578,15),(1589,16),(2348,17),(2357,18)],
    [(8,19),(30,20),(41,21),(53,10),(54,22),(788,23),(797,24),(798,25),(809,26),(1568,27),(1577,28),(1590,29),(2358,30),(3128,5)],
    [(8,22),(17,31),(30,32),(53,4),(54,19),(788,33),(797,34),(798,35),(809,36),(821,37),(1568,38),(1577,39),(1590,40),(2356,41),(2358,42),(3128,6)],
    [(52,43),(53,44),(65,11),(796,45),(797,46),(798,47),(2357,48),(2368,49),(2369,50),(2370,51),(3136,52),(3138,53)],
    [],
    [],
    [],
    [(808,54),(1588,55)],
    [(8,56),(9,57),(17,58),(788,59),(797,60),(798,61),(809,55),(1568,62),(2348,63)],
    [],
    [(40,56)],
    [(52,57),(796,64),(3136,65)],
    [(52,58),(788,64)],
    [(40,59)],
    [(28,54),(52,60),(1588,66)],
    [(52,61),(1588,67)],
    [(52,55),(1576,66)],
    [(40,62)],
    [(1576,67)],
    [],
    [(16,68)],
    [(52,56)],
    [(1576,69)],
    [],
    [(808,70)],
    [(16,68),(808,71)],
    [(796,70)],
    [],
    [(796,71)],
    [(1576,72)],
    [(40,69),(1576,72)],
    [(2356,73)],
    [(808,74),(2356,75)],
    [(1588,76)],
    [(808,77),(2356,78)],
    [(808,79),(2356,80)],
    [(36,81),(796,77),(2356,82)],
    [(2356,82)],
    [(1588,83)],
    [(28,74),(796,79)],
    [(1576,84)],
    [(8,69),(17,73),(30,75),(788,76),(797,78),(798,80),(809,82),(1568,83),(1578,85),(2348,86)],
    [(1576,84)],
    [(16,87),(17,88),(18,89),(1589,90),(2357,91)],
    [(64,57),(796,92),(2368,93),(3136,65)],
    [(40,87),(41,92),(53,64),(1577,94),(1588,95),(1589,96),(1590,97),(2356,98),(2358,99)],
    [(52,88),(2368,100),(3136,101)],
    [(52,89),(2368,102),(3136,103)],
    [(796,94),(816,104),(2368,105),(3136,106)],
    [(41,93),(796,95),(797,100),(798,102),(2358,107)],
    [(52,90),(796,96),(2356,105),(3136,106)],
    [(796,97),(2356,108)],
    [(53,65),(796,98),(797,101),(798,103),(2357,106)],
    [(796,99),(2356,108)],
    [(808,109)],
    [(796,109)],
    [],
    [(16,110)],
    [(8,110)],
    [],
    [(808,109)],
    [],
    [],
    [],
    [(40,110),(2356,111)],
    [(796,111)],
    [(40,109)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,112)],
    [],
    [],
    [],
    [],
    [],
    [(809,113),(1577,114)],
    [],
    [],
    [(16,113)],
    [(16,114)],
    [(52,110),(1588,115),(2356,111)],
    [(796,115)],
    [(1588,116),(2356,117)],
    [(29,115),(1578,118)],
    [(40,113),(1576,116),(2356,117)],
    [(1576,119)],
    [(41,111),(805,120),(1577,117)],
    [(1576,119)],
    [],
    [],
    [],
    [],
    [(2356,121)],
    [(796,116),(804,121)],
    [(796,117)],
    [(796,118),(816,121)],
    [(796,119)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,122),(808,123)],
    [],
    [],
    []]
  sample := (0x384412100a81826060b01426050c0503011048442c100a8402610078181e05048142c140a8502a110984430100b0180e060a8140e05,24), pos := 0x2018000000081806070781c0e0783c1f0703c0e0f, neg := 0x2b61da57923088410d2020c2000c00141c20c08205 }
def cuts : List Bound := [p7380e0k5.c.fact,p1398260k4.c.fact,p15a82a0k3.c.fact,p16b02c0k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown noKnown p16b02c0k3.claim) p15a82a0k3.claim) p1398260k4.claim) p7380e0k5.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge (treeBlock_merge block12 block16) (treeBlock_merge block20 block24))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block28 block32) (treeBlock_merge block36 block40)) (treeBlock_merge (treeBlock_merge block44 block48) (treeBlock_merge block52 block56)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 block72)) (treeBlock_merge (treeBlock_merge block76 block80) (treeBlock_merge block84 block88))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104)) (treeBlock_merge (treeBlock_merge block108 block112) (treeBlock_merge block116 block120)))))
end p17b82e0k6

namespace p17bdc00k4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x17bdc00, goal := 0x131800, stock := [0x5c00,0xb8000,0x108400,0x210800,0x421000,0x1084000,0x1700000], fuel := 4
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x70502c11050402c0c0a830300b0c05030110b0402a1009840300c07830140c0982c1c0b0b0502a140a84426110c0401c0c0782c140b,24), pos := 0x8200c0000000591c3424e30b8200c061e0381c1f07, neg := 0x5fd0e887331c508080084060200c03002a12a00505 }
def cuts : List Bound := [p739c00k3.c.fact,p139cc00k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p139cc00k3.claim) p739c00k3.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p17bdc00k4

namespace pf03defk8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf03def, goal := 0x901862, stock := [0xf,0x1e0,0x3c00,0x100421,0x200842,0x401084,0x802108,0xf00000], fuel := 8
  witnesses := [], count := 641
  forest := fun i => decodeNode 10 23 0xca27a1944f00289cc639350cd25118e4a2334935259250cd23f49647a3348ec6691618a22301a44492c86d259058cd20a31a412334820038fd00a1f200e3dc328770660ed0071c801436a01c64c038c880a17a4962e26345bd258b68ca56d18a2da3245a0638b424b16500e2c692c578628af00715c0142b692c560638ab0ca15518e2a8340540638a830e14e32029894051d870a0b0e54061c28092c500c6ca000d94061c27e6344fcc809e99013b3202743344dd268990d013061c25ac394b18709618d92c01b258c384acc68959901294a025064049cc689180d12331a244034488c68908cd11f61c23a6344746508c0d011761c22093443987085a4d90b31b21663542cc528598810b18a21603642d8728530e10a49b214636428c6a8518a50a3102143364286288500a50a00421494041d280830ca1064a020a6284158708099010049a1fe9403f58707e24d8fc31b1f86343f06287e00a4fc0041f80343e126879b0e0f219a1e23283b187073b0e0e44961c8336390654720078e461c1c601d3880227124d0dd61c1b89363706526e0c50dc00f1b833436c0506d8ca0d83141ac01d3540226a8020d53101a80113500106a0070d349a19ec38335258668c50cd01b19ac3832d26c658ca4cb18a19600832d8706424b0c819899003632126863b0e0c531b18a62a310010620020c318e17e31d2f86505c80d0b361c15e3282ad870510c50a119413832826c63a4d0c509a00913492c2606284c0c949661c12892c25006c4a30e09361c12432a2446284880489161c12062024066c4830e08a194914010224c684400408861c10e62021c66c438ca48718a10e6341fd8703d80a87b49e0f43281dd870399880730150e63341c8650390cd07119a0e0c381b0c6c3600a86c61c0d66341a5870340c746861c0c831d1906283200d86431e0c632818c050310c746118a0c20121846503000d06018e8be31417c0522f80205f61c0aec381592582b1880561948ac31415806c2b30e0553100a83141500542a00485461c0a693514d2582998805319b0a632a14c06c298078534968a492c148c562918a4523100a432b14863e290c50520158a401f1480262900205261c09e628134c782618a04c19a098c3812c652258ca04b31409401012802024b0e048310090329120650240c504801b09001e1218702398a44731408e62011c66c2380444700408e64c118c8022bd10437a2884f44109284210108427a20829401058982024d0401940800281012981f31003d7a2876f440ed8701da5083b4a00766420ecc521d98803b1a10763360ec06c1db1303a31a074f440e58841ca508393148726200e46841c8078397a2870f440e18841c2508384a00706420e0c521c18803819a8703140e12801b8d003702006e0340dc0381b8040377a286cf440d92841b19083631486c6200d86841b01083600f06cf450d5e881ab108354a106a9410d526a1aa4b03532106a6200d46841a81083500f06a01c0d40201ab1303449a0680400d00381a0040347a2066c420cd28419a500333100663420cc08419807833008066f440c1870180d0830021060c400bde88173d102d62105a6420b4c681680a82d7a20589420b126c158ca42b18e8563140ad8721530e02a49b85492c0a866e150cac2a18e8543140a8054153d10296210526350a4c40148d082919405201e0a526c140ca42818e8503140a006c1400d0280140500120a1e8813b1082731004e34209c0841380d02700f04e01009d8721330e02649b04c33709862a130c502601b04c012099e8811b0e023021046c390898701100d82231b042636080c681000d82001a040631079e880e30e01c1a1038042071e880dbd101a7a2032634064c6c0c18a41831003031e061e880ba4b01732102e02a05d8720b30e01631b82c621058c400b00781661c02a636054c520a98801518f02a0360540680a80781500e02ac390518700a18dc1431b02862005063c0a00d81400f028f4404d28409a4d41349602664204c6380981081301502601c04de8807a5080f01b01ef44039e8806b0e00d31a81a629034c40068d080d7a2018634030c520598800b19b01631e02de880524b00a321014634028684050ca80a015014c390258700498dc0931481262002466e048c7c0918a012629020c40040cd80819a01031e02006c0400d00800f01001002187203b0e00749b80e93501d2580398dc0731580e62001c66c038c780701b00e01e01c02003bd100649a80c934019258031908061a100c31c0180840300a80600e00c01001a4a202c940057a700ac4e01589802a538054a500a935015258029938051a700a340014654028ca00518e00a04e0140800280d00501500a028015e8a023d1004621008643010c6a0218a404310008342010668020c780402100801e010038023d14037a200694200d280018d0803021006f45009e8801250c024a10049350092580118a8021a100432a0086500101080201a00402a009e8a00bd10014a180293500525800990801315002342004654008c70010210020340040540083f80007b0000ee0001bc0002f800 i
  links := linkRows #[[(190,0),(222,1),(238,2),(246,3),(254,4)],
    [(42,5),(52,6),(66,7),(796,8),(810,9),(834,10),(1578,11),(1602,12),(2348,13),(2357,14),(2371,15),(3908,16),(3909,17)],
    [(42,18),(52,19),(66,20),(808,21),(810,22),(834,23),(1578,24),(2348,25),(2357,26),(2370,27),(2371,28),(3908,29),(3909,30)],
    [(66,31),(834,32),(2368,33),(2370,34),(3908,35),(3909,36)],
    [(28,37),(30,38),(66,39),(798,40),(820,41),(834,42),(1568,43),(1577,44),(1589,45),(1603,46),(3138,47),(3908,48),(3909,49)],
    [(40,50),(42,51),(52,52),(64,53),(78,54),(796,55),(808,56),(810,57),(832,58),(846,59),(1614,60),(2348,61),(2357,62),(2378,63),(2382,64),(3148,65),(3150,66),(3918,67),(4688,68),(4689,69)],
    [(16,70),(28,71),(42,72),(66,73),(796,74),(834,75),(1602,76),(2348,77),(2356,78),(2357,79),(3908,80)],
    [(16,81),(30,82),(54,83),(798,84),(822,85),(1568,86),(1577,78),(1579,87),(1591,88),(2348,89),(2357,90),(2359,91),(3128,92),(3129,93)],
    [(16,94),(30,95),(52,96),(54,97),(798,98),(820,99),(822,100),(1568,101),(1577,102)],
    [(30,70),(40,81),(54,94),(788,103),(799,104),(823,105),(1568,106),(1577,107),(1591,108),(3128,109),(3129,110)],
    [(28,71),(42,111),(52,82),(66,95),(810,112),(834,113),(1588,114),(1602,115),(2348,116),(3908,117)],
    [(30,73),(40,83),(52,96),(54,97),(798,118),(822,119),(1568,120),(1577,121)],
    [(28,74),(52,84),(66,98),(834,118),(1588,122),(3908,123)],
    [(30,75),(40,85),(52,99),(54,100),(798,113),(822,119),(834,124),(1568,125),(1577,126),(1589,127),(3128,128),(3908,129)],
    [(40,86),(66,101),(796,106),(834,120),(1602,125),(3908,130)],
    [(52,78),(54,131),(66,102),(796,107),(808,114),(834,121),(1576,122),(1602,126),(2370,132),(3908,133)],
    [(40,76),(52,88),(796,108),(808,115),(1600,127),(2356,132)],
    [(54,80),(64,92),(808,109),(822,117),(2358,123),(3128,130),(3137,133)],
    [(64,93),(808,110),(2380,128)],
    [(28,134),(42,135),(66,136),(796,137),(1602,138),(2348,139),(2357,140),(2370,141),(3908,142)],
    [(30,143),(54,144),(798,145),(1568,146),(1590,147),(1591,148),(3128,149),(3129,150)],
    [(28,151),(30,152),(52,153),(54,154),(798,155),(1568,156),(1577,157),(1590,158),(1601,141),(3128,159)],
    [(30,160),(54,151),(1568,161),(1569,162),(1591,163),(3128,164),(3129,165)],
    [(28,134),(42,166),(52,143),(66,152),(1602,167),(2348,168),(3908,169)],
    [(30,136),(40,144),(52,153),(54,154),(798,170),(1568,171),(1577,172),(1590,173)],
    [(28,137),(52,145),(66,155),(834,170),(1588,174),(3908,175)],
    [(40,146),(66,156),(834,171),(3908,176)],
    [(66,157),(834,172),(1576,174),(3908,177)],
    [(40,147),(54,158),(66,178),(822,173),(834,179),(3128,180),(3908,181)],
    [(40,138),(52,148),(76,141),(808,167)],
    [(54,142),(64,149),(820,164),(822,169),(1585,182),(2358,175),(3128,176),(3137,177)],
    [(64,150),(76,159),(820,165),(3148,180)],
    [(52,183),(54,184),(1588,185),(1590,186)],
    [(52,183),(54,184),(1590,187)],
    [(54,188),(3128,189),(3129,190)],
    [(52,185),(54,186),(66,191),(822,187),(3128,192),(3908,193)],
    [],
    [(3148,192)],
    [(18,194),(54,195),(788,196),(789,197),(823,198),(2358,199),(3128,200),(3129,201)],
    [(16,202),(30,203),(52,204),(66,205),(834,206),(1568,207),(3138,208),(3908,209)],
    [(18,210),(40,211),(52,212),(54,213),(788,214),(797,215),(809,216),(2358,217)],
    [(16,202),(30,218),(66,210),(808,219),(834,220),(1568,221),(1589,222),(3138,223),(3908,224)],
    [(18,204),(42,225),(54,211),(788,226),(797,227),(811,228),(823,229),(2348,230),(2359,231),(3128,232),(3129,233)],
    [(16,195),(18,205),(52,212),(54,213),(788,234),(797,235),(809,236),(2358,237)],
    [(66,214),(808,226),(834,234),(2370,238),(3908,239)],
    [(42,240),(66,215),(796,219),(820,227),(834,235),(1588,241),(1602,242),(3138,243),(3908,244)],
    [(66,216),(834,236),(1576,241),(3908,245)],
    [(28,206),(796,220),(820,229),(1576,242),(3136,246)],
    [(28,199),(30,208),(54,217),(66,247),(798,223),(822,237),(834,248),(1568,238),(1577,243),(1589,246),(3128,249),(3908,250)],
    [(40,200),(42,209),(810,224),(832,232),(2348,239),(2357,244),(2369,245)],
    [(40,201),(832,233),(3916,249)],
    [(16,251),(30,252),(66,253),(834,254),(1568,255),(2368,256),(2370,257),(3138,258),(3908,259)],
    [(16,260),(28,261),(64,262),(2356,263),(3148,264)],
    [(16,265),(28,266),(30,267),(66,268),(834,269),(1568,270),(1577,263),(1602,271),(2348,272),(2357,273),(2369,274),(2370,275),(3138,276),(3908,277),(3909,278)],
    [(30,279),(66,280),(834,281),(1568,282),(1577,283),(1602,284),(2370,285),(3908,286),(3909,287)],
    [(16,288),(28,289),(52,290),(64,291),(832,292),(2368,293),(2380,275)],
    [(28,251),(30,260),(40,265),(66,288),(788,294),(821,295),(1568,296),(1577,297),(1602,298),(2368,299),(2370,300),(3138,301),(3908,302),(3909,303)],
    [(30,304),(40,266),(66,289),(834,305),(1568,306),(1577,307),(2370,308),(3138,309),(3908,310)],
    [(28,261),(52,267),(64,279),(1588,311),(3148,312)],
    [(30,262),(54,313),(66,290),(822,314),(834,315),(1568,316),(1577,317),(1602,318),(2368,319),(2370,320),(3128,321),(3908,322),(3909,323)],
    [(28,253),(40,268),(52,280),(64,291)],
    [(28,254),(40,269),(52,281),(64,292),(796,305),(820,315),(3136,324)],
    [(40,270),(52,282),(796,296),(820,316),(2380,325)],
    [(52,263),(64,283),(796,297),(808,311),(832,317)],
    [(40,326),(808,327),(2356,328),(3148,329)],
    [(40,271),(52,284),(796,298),(820,318),(2368,330),(3908,331)],
    [(40,256),(42,264),(66,332),(796,299),(810,312),(820,319),(2348,325),(2366,329),(2370,333),(3908,334),(3909,335)],
    [(40,257),(52,285),(64,293),(76,275),(796,300),(808,308),(820,320),(2364,329),(2368,330),(3908,336)],
    [(40,258),(52,276),(796,301),(808,309),(1600,324)],
    [(52,259),(64,277),(76,286),(808,302),(820,310),(844,322),(1600,337)],
    [(64,278),(76,287),(808,303),(844,323),(1612,338),(3160,331),(3928,336)],
    [(8,339),(17,340),(822,341),(1568,342),(1576,343),(1577,344),(3128,345)],
    [(30,346),(54,347),(788,348),(808,349),(809,350),(1568,351),(3128,352)],
    [(16,353)],
    [(16,354),(1576,355)],
    [(18,353),(54,354),(808,356),(809,357),(3128,358)],
    [(16,347),(820,359),(1576,360),(1596,361)],
    [(16,341),(820,359),(1576,362)],
    [(16,342),(28,348)],
    [(16,343),(28,349),(54,355),(796,356),(822,360),(1590,362),(3128,363)],
    [(16,344),(28,350),(796,357)],
    [(28,345),(40,352),(1576,358),(3136,363)],
    [(8,364),(19,365),(31,366),(43,367),(788,368),(797,343),(799,369),(811,370),(1568,371),(1577,372),(1579,373),(2348,374),(2349,375)],
    [(30,376),(54,377),(808,349),(810,378),(822,379),(1568,380),(2348,381),(2357,382),(3128,383)],
    [(18,384),(42,385),(788,386),(797,355),(1568,387)],
    [(54,384),(808,356),(3128,388)],
    [(18,377),(42,385),(54,389),(788,390),(797,360),(809,391),(1568,392),(2348,393),(3128,394)],
    [(16,368),(54,386),(822,390),(3128,395)],
    [(16,369),(28,378)],
    [(16,370),(28,379),(820,391),(1576,362)],
    [(16,371),(30,381),(54,387),(822,392)],
    [(16,372),(30,382)],
    [(16,373)],
    [(28,374),(42,383),(1578,388),(2348,395),(2357,363)],
    [(28,375),(1600,393)],
    [(8,396),(41,397),(788,398),(797,399)],
    [(52,400),(808,401)],
    [(18,402),(788,403),(797,404)],
    [(40,405)],
    [(52,402),(808,406),(1596,407)],
    [(18,400),(54,408),(788,409),(797,410),(3128,411)],
    [(40,405)],
    [(16,398),(52,403),(820,409)],
    [(16,399),(28,401),(52,404),(796,406),(820,410)],
    [(18,339),(28,364),(54,396),(797,412),(3128,413)],
    [(28,340),(52,365),(1588,414)],
    [(40,367),(52,397)],
    [(28,368),(54,398),(3128,415)],
    [(40,343),(42,416),(54,399),(788,412),(797,414),(1590,417),(3128,418)],
    [(28,341),(40,370),(1576,417)],
    [(42,345),(52,374),(1568,413),(2348,415),(2357,418)],
    [(52,375)],
    [(820,419)],
    [(16,346),(52,376),(820,420)],
    [(16,347),(40,377),(52,400),(808,421),(820,422)],
    [(30,419),(40,349),(42,423),(54,401),(798,420),(822,421),(1568,424),(3128,425)],
    [(40,379),(820,422)],
    [(28,351),(40,380),(1576,424)],
    [(40,352),(64,383),(2368,425)],
    [(16,354),(40,384),(52,402),(808,426)],
    [(28,385),(40,405)],
    [(28,386),(52,403)],
    [(40,355),(52,404),(796,426),(2364,427)],
    [(40,356),(42,428),(54,406),(822,426),(3128,429)],
    [(40,358),(64,388),(2368,429)],
    [(28,389),(40,408)],
    [(28,390),(52,409)],
    [(40,360),(52,410),(796,421),(1588,430)],
    [(28,359),(40,391),(796,422),(1576,430)],
    [(52,393)],
    [(52,394),(64,411)],
    [(52,395),(808,415)],
    [(16,416),(28,423),(796,428)],
    [(40,362),(796,417),(1588,430)],
    [(64,363),(808,418),(820,425),(2356,429)],
    [(788,431),(809,432),(822,433),(1568,434),(3128,435)],
    [(16,436),(1588,437)],
    [(16,438)],
    [(18,436),(54,438),(809,439),(3128,440)],
    [],
    [(28,431)],
    [(28,432),(40,437),(796,439)],
    [(28,433)],
    [(40,435),(1576,440)],
    [(822,441),(1568,442),(3128,443)],
    [(18,444),(788,445),(810,446)],
    [(54,444),(3128,447)],
    [(54,445),(3128,448)],
    [(42,446),(54,449),(2348,450),(3128,451)],
    [(28,441)],
    [(42,443),(805,452),(1578,447),(2348,448)],
    [(2368,450)],
    [(788,453),(2348,454)],
    [(832,433)],
    [(18,455),(788,456),(797,457)],
    [(808,458)],
    [(52,455),(808,459)],
    [(52,456)],
    [(52,457),(796,459)],
    [(40,458)],
    [(40,454)],
    [(788,460)],
    [(54,453),(3128,461)],
    [(28,460)],
    [],
    [(2348,461)],
    [(64,454)],
    [],
    [(40,441),(64,433)],
    [(28,434),(40,442)],
    [(40,435),(64,443)],
    [(16,438),(40,444),(52,455),(808,462)],
    [(28,445),(52,456)],
    [(52,457),(796,462)],
    [(28,446),(40,458)],
    [(54,459),(822,462),(3128,463)],
    [(40,440),(64,447),(2368,463)],
    [(52,448)],
    [(2356,463)],
    [(52,464)],
    [(28,449),(52,464)],
    [(52,450)],
    [(52,451)],
    [(64,452)],
    [],
    [(808,465)],
    [],
    [(40,465)],
    [(40,465)],
    [],
    [(797,466)],
    [(796,467)],
    [],
    [],
    [],
    [(8,468)],
    [(8,469),(1578,470)],
    [(54,469),(1590,471),(3128,472)],
    [(16,468)],
    [(2356,473)],
    [(42,470),(54,474),(788,471),(809,473),(817,475),(2348,476),(3128,477)],
    [(1568,472)],
    [(3136,476)],
    [(8,478),(788,479),(809,480),(2358,481),(3128,482)],
    [],
    [(54,483),(788,484),(2348,485),(3128,486)],
    [],
    [(40,483),(2356,487)],
    [(16,478),(40,484)],
    [(16,481),(820,487)],
    [(28,482),(64,486)],
    [(28,488)],
    [(8,489),(17,490),(1568,491)],
    [(8,492),(17,493),(29,494)],
    [(1576,495)],
    [(28,489),(52,492)],
    [(16,488),(40,490),(52,493),(808,496)],
    [(52,494),(796,496)],
    [(40,495)],
    [(40,497),(820,498)],
    [(18,497),(30,499),(54,488),(788,500),(809,501),(2358,502),(3128,503)],
    [(2356,504)],
    [(16,479),(796,500)],
    [(16,480),(28,498),(808,501)],
    [(16,481),(808,502),(820,504)],
    [(28,482),(1588,503)],
    [(17,505),(29,506)],
    [(54,489),(3128,507)],
    [(30,508),(42,505),(54,490),(810,509),(822,510),(2348,511),(3128,512)],
    [(40,506),(796,509)],
    [(16,483),(796,510)],
    [(18,485),(54,491),(797,511),(3128,513)],
    [],
    [(30,486),(1568,507),(1577,512),(3128,513)],
    [],
    [(52,492)],
    [(52,493),(808,514)],
    [(52,494),(796,514)],
    [(16,470),(40,495)],
    [],
    [(820,507)],
    [(16,499),(52,508),(820,515)],
    [(30,515),(54,496),(822,514),(3128,516)],
    [(808,510),(2356,517)],
    [(796,502),(1588,517)],
    [(808,503),(832,512),(2368,516)],
    [(2356,516)],
    [(28,487),(796,504),(1576,517)],
    [(52,518)],
    [(16,474),(52,518)],
    [(40,476)],
    [(40,477)],
    [(8,519),(41,520),(788,521),(1588,522),(1590,523),(2358,524),(3128,525)],
    [(2368,526)],
    [],
    [(2356,527)],
    [(16,521),(1600,528)],
    [(16,522),(30,526),(1568,528),(3128,529)],
    [(16,523)],
    [(16,524),(820,527)],
    [(28,525)],
    [(1576,530),(2368,531)],
    [(808,532),(2368,533)],
    [(2368,534)],
    [(16,530),(28,532)],
    [(16,531),(28,533),(52,534)],
    [(8,535),(41,536),(788,537),(797,530),(822,538),(1568,539),(1577,540),(1589,541),(1590,542),(2358,543),(3128,544),(3129,545)],
    [(54,546),(788,547),(1568,548),(1577,549),(1589,550),(1590,551),(2358,552),(3128,553)],
    [(808,532)],
    [],
    [(16,546),(2356,554)],
    [(16,537)],
    [(16,538),(3128,555)],
    [(16,539),(28,548)],
    [(16,540),(28,549)],
    [(16,541),(28,550)],
    [(16,542),(28,551)],
    [(16,543),(28,552),(820,554)],
    [(28,544),(40,553)],
    [(28,545),(832,556),(2380,555)],
    [(808,557)],
    [],
    [],
    [],
    [(28,557)],
    [(1588,558),(3128,559)],
    [(1588,558)],
    [(820,560)],
    [(2380,559)],
    [(1588,561),(1600,542)],
    [(52,562),(1588,563),(1600,551)],
    [(52,564),(1588,565)],
    [],
    [(16,562),(40,564)],
    [(16,561),(28,563),(40,565)],
    [(16,519),(28,535),(1600,566)],
    [(28,520),(40,536),(2368,567)],
    [(28,537),(1600,568)],
    [(40,530)],
    [(28,538),(1588,569),(3128,570)],
    [(28,522),(30,531),(54,571),(788,566),(809,567),(1568,568),(1590,572),(3128,573),(3129,574)],
    [(28,523),(52,561),(64,542),(1588,569),(3128,575)],
    [(28,524),(40,543)],
    [(40,525),(52,544)],
    [(52,545),(832,576),(2380,570),(3148,575)],
    [],
    [(28,546),(52,562),(2356,577)],
    [(28,547)],
    [],
    [(52,563),(64,551)],
    [(40,552),(820,577)],
    [(52,553),(820,578)],
    [(40,532),(52,557)],
    [(28,533)],
    [(1600,579)],
    [(1600,580)],
    [(52,564)],
    [(1600,581)],
    [],
    [(1588,582),(3128,583)],
    [(30,534),(42,579),(54,584),(810,580),(1568,581),(1590,585),(2348,586),(3128,587),(3129,588)],
    [(52,565),(1588,582),(3128,589)],
    [(2368,586)],
    [],
    [(2380,583),(3148,589)],
    [(28,527),(40,554),(796,577)],
    [(796,568),(808,581)],
    [(2368,590)],
    [],
    [],
    [(40,590)],
    [(40,558),(796,569),(808,582)],
    [(52,555),(64,559),(808,570),(832,583),(1600,591)],
    [(16,571),(40,584)],
    [(796,572),(808,585),(3128,592)],
    [(52,529),(1576,573),(1600,587)],
    [(796,593),(832,594),(1576,574),(1600,588),(3148,592)],
    [(808,575),(832,589)],
    [(64,560),(808,578)],
    [(52,556),(796,576),(2380,591)],
    [(796,595)],
    [(808,596)],
    [(796,597)],
    [],
    [(8,595),(17,596),(810,597),(2348,598)],
    [],
    [(2356,598)],
    [(40,599)],
    [(28,600)],
    [],
    [(18,599),(42,600),(788,601),(2348,602)],
    [],
    [(796,601)],
    [(1588,602)],
    [],
    [(28,603)],
    [(16,603)],
    [(42,603),(2348,604)],
    [],
    [(1588,604)],
    [(796,605),(804,606)],
    [(16,600),(808,605)],
    [(1588,606)],
    [(16,597),(808,605)],
    [(28,598),(40,602),(1576,604)],
    [(17,595),(788,607),(809,608),(2348,609)],
    [(808,596)],
    [(1588,610)],
    [],
    [(2348,611)],
    [],
    [(796,597)],
    [(8,607)],
    [(8,608),(29,610)],
    [],
    [(788,609),(1568,611),(1577,598)],
    [],
    [(40,599)],
    [(28,600),(40,612)],
    [],
    [(40,612)],
    [(796,601)],
    [],
    [],
    [(1588,602)],
    [(28,603)],
    [],
    [],
    [],
    [(1588,604)],
    [],
    [],
    [(16,612),(796,605)],
    [],
    [],
    [],
    [(28,611)],
    [],
    [],
    [],
    [],
    [(28,613)],
    [(40,613)],
    [(28,614)],
    [],
    [(16,614)],
    [],
    [(40,614)],
    [],
    [],
    [],
    [(16,613)],
    [],
    [(28,595)],
    [(40,609)],
    [(40,596)],
    [(40,611)],
    [],
    [(28,597)],
    [(52,598)],
    [],
    [(40,599)],
    [(28,600),(40,613)],
    [(28,612)],
    [],
    [(28,601)],
    [(52,602)],
    [(28,603),(40,614)],
    [],
    [],
    [(52,604)],
    [(28,605)],
    [],
    [],
    [],
    [],
    [],
    [(40,615)],
    [(16,615)],
    [],
    [(16,615)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,616)],
    [],
    [(16,616)],
    [],
    [(40,616)],
    [],
    [],
    [(40,616)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(816,617)],
    [],
    [(808,618),(1588,617)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,619)],
    [(16,619)],
    [],
    [(40,619)],
    [(40,620)],
    [(28,620)],
    [],
    [],
    [(16,620)],
    [],
    [],
    [],
    [(28,621)],
    [(16,621)],
    [],
    [],
    [(28,621)],
    [],
    [],
    [],
    [],
    [(40,619)],
    [],
    [],
    [],
    [],
    [(820,622)],
    [(1588,623)],
    [(820,624)],
    [(8,622),(29,623),(788,624),(2348,625)],
    [],
    [],
    [],
    [],
    [],
    [(16,624)],
    [(796,625)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(2348,626)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(52,627),(1600,626)],
    [(1576,628)],
    [],
    [],
    [],
    [],
    [],
    [(40,628)],
    [],
    [(16,628)],
    [(28,626),(820,629)],
    [(16,627),(1600,629)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(16,622)],
    [(28,623)],
    [],
    [],
    [(40,626),(820,630)],
    [],
    [(2348,631)],
    [(40,625)],
    [(820,632),(2368,631)],
    [],
    [(40,627),(1600,630)],
    [(28,628)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(2348,633)],
    [],
    [],
    [(820,634),(2368,633)],
    [],
    [],
    [(40,629),(796,630)],
    [(796,635),(820,636),(1576,631),(1588,633)],
    [(820,634),(2368,635)],
    [(796,632),(820,634),(2368,636)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(796,637)],
    [(808,637)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(40,638)],
    [(820,638)],
    [],
    [(16,638)],
    [(28,638)],
    [(808,639)],
    [(1588,639)],
    [(808,640)],
    [(1588,640)],
    [(808,640)],
    [(796,639),(808,640)],
    [],
    [],
    [],
    []]
  sample := (0x181400050a8041a01040040e01010042c170a85c0e170b0502a1406830100c0502c060b0b0180e06010182a05068140e05018040001,24), pos := 0x1f00001c000000c003e03e3c0301c000f00c000fc3e0003, neg := 0x21b090980d0a0760e4209010400201100a080c4444c20123 }
def cuts : List Bound := [pf03de0k7.c.fact,pf001efk6.c.fact,pf03c0fk6.c.fact,p701c07k5.c.fact,pb0016bk5.c.fact,pd035a0k5.c.fact,pe0380ek5.c.fact,pf03c00k4.c.fact,p1ce0k3.c.fact,p300063k3.c.fact,p300c03k3.c.fact,pa0014ak3.c.fact,pa0280ak3.c.fact,pb0000bk3.c.fact,pb00160k3.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown pb00160k3.claim) pb0000bk3.claim) pa0280ak3.claim) pa0014ak3.claim) p300c03k3.claim) p300063k3.claim) p1ce0k3.claim) pf03c00k4.claim) pe0380ek5.claim) pd035a0k5.claim) pb0016bk5.claim) p701c07k5.claim) pf03c0fk6.claim) pf001efk6.claim) pf03de0k7.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block216 : treeBlock 216 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block220 : treeBlock 220 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block224 : treeBlock 224 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block228 : treeBlock 228 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block232 : treeBlock 232 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block236 : treeBlock 236 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block240 : treeBlock 240 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block244 : treeBlock 244 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block248 : treeBlock 248 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block252 : treeBlock 252 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block256 : treeBlock 256 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block260 : treeBlock 260 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block264 : treeBlock 264 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block268 : treeBlock 268 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block272 : treeBlock 272 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block276 : treeBlock 276 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block280 : treeBlock 280 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block284 : treeBlock 284 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block288 : treeBlock 288 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block292 : treeBlock 292 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block296 : treeBlock 296 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block300 : treeBlock 300 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block304 : treeBlock 304 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block308 : treeBlock 308 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block312 : treeBlock 312 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block316 : treeBlock 316 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block320 : treeBlock 320 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block324 : treeBlock 324 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block328 : treeBlock 328 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block332 : treeBlock 332 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block336 : treeBlock 336 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block340 : treeBlock 340 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block344 : treeBlock 344 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block348 : treeBlock 348 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block352 : treeBlock 352 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block356 : treeBlock 356 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block360 : treeBlock 360 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block364 : treeBlock 364 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block368 : treeBlock 368 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block372 : treeBlock 372 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block376 : treeBlock 376 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block380 : treeBlock 380 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block384 : treeBlock 384 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block388 : treeBlock 388 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block392 : treeBlock 392 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block396 : treeBlock 396 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block400 : treeBlock 400 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block404 : treeBlock 404 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block408 : treeBlock 408 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block412 : treeBlock 412 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block416 : treeBlock 416 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block420 : treeBlock 420 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block424 : treeBlock 424 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block428 : treeBlock 428 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block432 : treeBlock 432 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block436 : treeBlock 436 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block440 : treeBlock 440 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block444 : treeBlock 444 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block448 : treeBlock 448 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block452 : treeBlock 452 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block456 : treeBlock 456 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block460 : treeBlock 460 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block464 : treeBlock 464 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block468 : treeBlock 468 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block472 : treeBlock 472 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block476 : treeBlock 476 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block480 : treeBlock 480 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block484 : treeBlock 484 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block488 : treeBlock 488 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block492 : treeBlock 492 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block496 : treeBlock 496 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block500 : treeBlock 500 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block504 : treeBlock 504 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block508 : treeBlock 508 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block512 : treeBlock 512 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block516 : treeBlock 516 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block520 : treeBlock 520 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block524 : treeBlock 524 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block528 : treeBlock 528 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block532 : treeBlock 532 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block536 : treeBlock 536 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block540 : treeBlock 540 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block544 : treeBlock 544 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block548 : treeBlock 548 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block552 : treeBlock 552 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block556 : treeBlock 556 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block560 : treeBlock 560 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block564 : treeBlock 564 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block568 : treeBlock 568 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block572 : treeBlock 572 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block576 : treeBlock 576 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block580 : treeBlock 580 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block584 : treeBlock 584 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block588 : treeBlock 588 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block592 : treeBlock 592 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block596 : treeBlock 596 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block600 : treeBlock 600 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block604 : treeBlock 604 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block608 : treeBlock 608 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block612 : treeBlock 612 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block616 : treeBlock 616 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block620 : treeBlock 620 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block624 : treeBlock 624 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block628 : treeBlock 628 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block632 : treeBlock 632 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block636 : treeBlock 636 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block640 : treeBlock 640 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 block4) (treeBlock_merge block8 (treeBlock_merge block12 block16))) (treeBlock_merge (treeBlock_merge block20 block24) (treeBlock_merge block28 (treeBlock_merge block32 block36)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block40 block44) (treeBlock_merge block48 (treeBlock_merge block52 block56))) (treeBlock_merge (treeBlock_merge block60 block64) (treeBlock_merge block68 (treeBlock_merge block72 block76))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block80 block84) (treeBlock_merge block88 (treeBlock_merge block92 block96))) (treeBlock_merge (treeBlock_merge block100 block104) (treeBlock_merge block108 (treeBlock_merge block112 block116)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block120 block124) (treeBlock_merge block128 (treeBlock_merge block132 block136))) (treeBlock_merge (treeBlock_merge block140 block144) (treeBlock_merge block148 (treeBlock_merge block152 block156)))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block160 block164) (treeBlock_merge block168 (treeBlock_merge block172 block176))) (treeBlock_merge (treeBlock_merge block180 block184) (treeBlock_merge block188 (treeBlock_merge block192 block196)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block200 block204) (treeBlock_merge block208 (treeBlock_merge block212 block216))) (treeBlock_merge (treeBlock_merge block220 block224) (treeBlock_merge block228 (treeBlock_merge block232 block236))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block240 block244) (treeBlock_merge block248 (treeBlock_merge block252 block256))) (treeBlock_merge (treeBlock_merge block260 block264) (treeBlock_merge block268 (treeBlock_merge block272 block276)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block280 block284) (treeBlock_merge block288 (treeBlock_merge block292 block296))) (treeBlock_merge (treeBlock_merge block300 block304) (treeBlock_merge block308 (treeBlock_merge block312 block316))))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block320 block324) (treeBlock_merge block328 (treeBlock_merge block332 block336))) (treeBlock_merge (treeBlock_merge block340 block344) (treeBlock_merge block348 (treeBlock_merge block352 block356)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block360 block364) (treeBlock_merge block368 (treeBlock_merge block372 block376))) (treeBlock_merge (treeBlock_merge block380 block384) (treeBlock_merge block388 (treeBlock_merge block392 block396))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block400 block404) (treeBlock_merge block408 (treeBlock_merge block412 block416))) (treeBlock_merge (treeBlock_merge block420 block424) (treeBlock_merge block428 (treeBlock_merge block432 block436)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block440 block444) (treeBlock_merge block448 (treeBlock_merge block452 block456))) (treeBlock_merge (treeBlock_merge block460 block464) (treeBlock_merge block468 (treeBlock_merge block472 block476)))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block480 block484) (treeBlock_merge block488 (treeBlock_merge block492 block496))) (treeBlock_merge (treeBlock_merge block500 block504) (treeBlock_merge block508 (treeBlock_merge block512 block516)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block520 block524) (treeBlock_merge block528 (treeBlock_merge block532 block536))) (treeBlock_merge (treeBlock_merge block540 block544) (treeBlock_merge block548 (treeBlock_merge block552 block556))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block560 block564) (treeBlock_merge block568 (treeBlock_merge block572 block576))) (treeBlock_merge (treeBlock_merge block580 block584) (treeBlock_merge block588 (treeBlock_merge block592 block596)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block600 block604) (treeBlock_merge block608 (treeBlock_merge block612 block616))) (treeBlock_merge (treeBlock_merge block620 (treeBlock_merge block624 block628)) (treeBlock_merge block632 (treeBlock_merge block636 block640))))))))
end pf03defk8

namespace pf7bde0k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0xf7bde0, goal := 0x931860, stock := [0x1e0,0x3c00,0x78000,0x108420,0x210840,0x421080,0x842100,0xf00000], fuel := 7
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x50301a0b0402c0e0b090181e06050181e050b05c2a170385c2c140a8502a11090401a0c040301e0b0502c2c06038182a05068140e05,24), pos := 0xf80000e0008005807e0278011807000600f001e00f001f, neg := 0xdc1468038210b019004c048700600d0240c20122302089 }
def cuts : List Bound := [p739ce0k6.c.fact,pd6b5a0k6.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown pd6b5a0k6.claim) p739ce0k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end pf7bde0k7

namespace p17bdee0k7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x17bdee0, goal := 0x131860, stock := [0x2e0,0x5c00,0xb8000,0x108420,0x210840,0x421080,0x1084200,0x1700000], fuel := 7
  witnesses := [], count := 213
  forest := fun i => decodeNode 8 20 0x10ca028c2024ba01c9d31c993249792c8f6208f31c8d92c7d31c7c0347c0107c628790347801c7892c726286f92c6c01a6c3286692c5f32a5f3285d3285b6285a6305801058628576285601c566285501c553285431c4d3284b3284a628446203e3143e0263e0123e0113e0083e3283c0103b628376283401c320283092c2f62a2f01d2f0082f3282c3282b01c2b01c2a31c26010226302101c2001c1fc381b6361bc381a93419c38186361862918628186201803618c38169361663616c38159361563615c38146361462014934136341362812c38113361131d1131c1102611c38109361063610026106340f3340fc380e9360e32a0e3280ec380d9360d6360d32a0d3290d3280d3280c31c0cc380b6360b6200b3360b3140b9340a6340a33c0a6360962909628096200931e0931d0931409032090290901e0901d090120901109008099360892c0862a0862908620083320832a083290831e0831d083140804007c38069360692c06636066200631e0631d063140603606034069340531c0503405c38049360492c046360462904620043360432a0402a04029040110401004008046340332803040030340392c0262a026200232a0231e0231d023140201e0201d02012020110200802c3801937019360192c01637016360162b0162a0162901620013370132b0132a013290131f0131e0131d01315013140103701036010350102b010290101f0101e0101301008010b900 i
  links := linkRows #[[(185,0)],
    [(8,1),(19,2),(30,3),(31,4),(41,5),(43,6),(53,7),(54,8),(55,9),(788,10),(789,11),(797,12),(798,13),(799,14),(809,15),(810,16),(811,17),(823,18),(1568,19),(1577,20),(1578,21),(1579,22),(1590,23),(1591,24),(2348,25),(2358,26),(2359,27),(3128,28)],
    [(8,29),(17,30),(18,31),(29,32),(30,33),(788,34),(797,35),(798,36),(810,37),(1568,38),(1578,39),(2348,40)],
    [(52,41),(64,42),(808,43),(1588,44)],
    [(8,45),(16,46),(17,47),(41,48),(42,49),(810,50),(822,51),(1568,52),(1577,53),(1590,54),(2348,55),(2358,56),(3128,57)],
    [(52,58),(796,59),(2356,60)],
    [(18,41),(30,58),(52,61),(54,62),(788,63),(797,64),(798,65),(809,44),(1568,66),(1577,60),(1590,67),(2348,68),(2358,69),(3128,70)],
    [(64,71)],
    [(18,42),(40,61),(42,71),(788,72),(797,73),(798,74),(809,75),(810,76),(818,77),(1568,78),(1577,79),(1578,80),(2348,81),(2358,82)],
    [(8,83),(17,84),(18,85),(29,86),(30,87),(41,88),(50,89),(788,90),(797,91),(798,92),(821,54),(1568,93),(1576,94),(1577,95),(1590,96)],
    [(40,62),(828,97),(1588,98),(2356,99),(2368,69)],
    [(8,29),(18,45),(29,63),(53,72),(54,83),(788,100),(822,101),(1568,102),(1590,103),(3128,104)],
    [(796,105),(808,106)],
    [(8,30),(17,43),(41,64),(53,73),(54,84),(788,105),(808,107),(809,108),(810,109),(1590,110),(2358,111),(3128,112)],
    [(8,31),(16,46),(17,59),(41,65),(53,74),(54,85),(808,113),(810,114),(2358,115),(3128,116)],
    [(28,47),(820,117),(1588,118)],
    [(8,32),(30,48),(38,119),(41,44),(53,75),(54,86),(788,106),(796,107),(797,108),(798,117),(1590,120),(2358,121),(3128,122)],
    [(8,33),(18,49),(38,123),(53,76),(54,87),(796,124),(797,125),(822,126),(3128,127)],
    [(796,109),(1576,128)],
    [(52,88),(1588,129),(1600,110),(2356,130),(2368,121)],
    [(8,34),(29,66),(53,78),(54,90),(788,100),(1568,131),(1590,132),(3128,133)],
    [(8,35),(41,60),(53,79),(54,91),(796,113),(797,118),(1590,134),(2358,135),(3128,136)],
    [(8,36),(53,80),(54,92),(796,124),(797,128),(1590,137),(2358,138),(3128,139)],
    [(28,50),(796,114),(808,125)],
    [(8,37),(29,67),(41,98),(54,140),(788,101),(797,120),(798,126),(809,129),(821,110),(1568,141),(1576,142),(1577,143),(1589,138),(1590,144),(3128,145)],
    [(28,51),(64,54),(1576,134),(2356,146),(2368,135)],
    [(8,38),(30,55),(53,81),(54,93),(788,102),(1568,131),(1590,141),(3128,147)],
    [(8,39),(30,56),(40,94),(41,99),(53,69),(788,103),(797,111),(798,115),(809,130),(821,121),(1568,132),(1576,142),(1577,146),(1589,135),(1590,148),(3128,149)],
    [(52,95),(1576,137),(1588,143),(1600,138)],
    [(8,40),(42,57),(53,70),(1568,104),(1577,112),(1578,116),(1589,122),(1590,127),(2348,133),(2357,136),(2358,139),(3128,147)],
    [],
    [(28,150)],
    [(28,151)],
    [(16,150),(1584,152)],
    [(16,153)],
    [],
    [(16,151)],
    [(16,153)],
    [(796,154)],
    [],
    [(796,154)],
    [],
    [(28,155)],
    [(28,156),(808,157)],
    [(40,155),(52,156),(808,158)],
    [(52,157),(796,158)],
    [],
    [(8,159),(29,160),(1578,161),(2348,162)],
    [(40,163)],
    [(16,163)],
    [(28,164)],
    [(28,164)],
    [(1576,165)],
    [(16,159)],
    [(16,160)],
    [(1576,166)],
    [],
    [(16,161),(808,165),(1576,166)],
    [(796,162)],
    [(16,167)],
    [(40,167),(808,168)],
    [(796,168)],
    [(8,169),(17,170),(18,171),(29,157),(38,172),(788,173),(1568,174)],
    [],
    [(52,169)],
    [(16,155),(52,170),(808,158)],
    [(16,167),(52,171),(808,168)],
    [(52,173)],
    [(1576,175)],
    [(52,174)],
    [(1576,175)],
    [],
    [],
    [(28,169)],
    [(16,156),(40,170),(808,176)],
    [(40,171),(808,177)],
    [(40,157),(796,176)],
    [(796,178)],
    [(40,172)],
    [(28,173)],
    [(796,177)],
    [(796,178)],
    [],
    [],
    [(808,179)],
    [(28,180),(1576,181)],
    [(28,182),(1576,183)],
    [(16,180),(1576,184)],
    [(16,185),(1584,186)],
    [(1588,184)],
    [(1576,187)],
    [(808,188)],
    [(16,182)],
    [(16,185),(808,189)],
    [],
    [(8,179),(17,181),(18,183),(26,187),(41,184),(788,188),(797,166),(810,190),(2348,191)],
    [(796,189)],
    [],
    [],
    [(1576,175)],
    [],
    [],
    [(808,192)],
    [],
    [(40,179),(808,192)],
    [],
    [],
    [],
    [(8,150),(26,193),(29,158),(41,176),(42,180),(2348,194)],
    [],
    [],
    [(1576,195)],
    [(40,181),(1576,195)],
    [(1588,194)],
    [(8,151),(29,168),(41,177),(42,182),(2348,196)],
    [],
    [(16,161),(40,183)],
    [(28,162),(1588,196)],
    [(16,163)],
    [],
    [(28,197),(52,198),(796,193)],
    [(1576,199)],
    [(40,184),(1576,199)],
    [(1576,194)],
    [(16,200),(52,201),(796,202)],
    [(8,153),(14,202),(41,178),(42,185),(2348,203)],
    [(16,164)],
    [],
    [(1576,203)],
    [],
    [(1576,199)],
    [(1576,195)],
    [],
    [(40,188)],
    [],
    [],
    [],
    [(1576,196)],
    [(40,189)],
    [],
    [(1576,203)],
    [(796,204)],
    [],
    [(8,154),(30,204),(41,175),(788,192),(797,195),(809,199),(1568,205),(2348,206)],
    [],
    [],
    [(2356,205)],
    [(28,165),(40,166)],
    [],
    [(28,190)],
    [(52,191),(2356,206)],
    [(804,207)],
    [],
    [(16,207),(796,208)],
    [],
    [],
    [],
    [(28,209)],
    [(16,209)],
    [(40,209)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(28,209)],
    [],
    [],
    [],
    [],
    [],
    [(28,209)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(36,210)],
    [(16,210)],
    [],
    [],
    [],
    [],
    [],
    [],
    [(40,211)],
    [],
    [],
    [],
    [],
    [(16,211)],
    [],
    [],
    [(16,212)],
    [(40,212)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  sample := (0x7830140c04830260b0702c0e0b0781814060781412050b0502a140a84426110c0401c0c0782c140b0482c2c06070180e060a8140e05,24), pos := 0x3000000000e00d001f02fc00f003000e00fc01e003c01f, neg := 0x3a12384728042015001802c380c0928480490148244025 }
def cuts : List Bound := [p739ce0k6.c.fact,p1705ee0k6.c.fact,p17b82e0k6.c.fact,pbdee0k4.c.fact,p139ce60k4.c.fact,p15ad6a0k4.c.fact,p17bdc00k4.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown noKnown p17bdc00k4.claim) p15ad6a0k4.claim) p139ce60k4.claim) pbdee0k4.claim) p17b82e0k6.claim) p1705ee0k6.claim) p739ce0k6.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : treeBlock 0 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : treeBlock 4 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : treeBlock 8 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : treeBlock 12 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : treeBlock 16 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : treeBlock 20 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : treeBlock 24 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : treeBlock 28 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : treeBlock 32 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : treeBlock 36 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : treeBlock 40 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : treeBlock 44 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : treeBlock 48 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : treeBlock 52 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : treeBlock 56 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : treeBlock 60 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block64 : treeBlock 64 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block68 : treeBlock 68 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block72 : treeBlock 72 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block76 : treeBlock 76 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block80 : treeBlock 80 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block84 : treeBlock 84 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block88 : treeBlock 88 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block92 : treeBlock 92 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block96 : treeBlock 96 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block100 : treeBlock 100 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block104 : treeBlock 104 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block108 : treeBlock 108 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block112 : treeBlock 112 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block116 : treeBlock 116 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block120 : treeBlock 120 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block124 : treeBlock 124 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block128 : treeBlock 128 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block132 : treeBlock 132 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block136 : treeBlock 136 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block140 : treeBlock 140 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block144 : treeBlock 144 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block148 : treeBlock 148 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block152 : treeBlock 152 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block156 : treeBlock 156 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block160 : treeBlock 160 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block164 : treeBlock 164 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block168 : treeBlock 168 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block172 : treeBlock 172 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block176 : treeBlock 176 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block180 : treeBlock 180 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block184 : treeBlock 184 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block188 : treeBlock 188 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block192 : treeBlock 192 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block196 : treeBlock 196 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block200 : treeBlock 200 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block204 : treeBlock 204 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block208 : treeBlock 208 4 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block212 : treeBlock 212 1 (c.check cuts) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block0 (treeBlock_merge block4 block8)) (treeBlock_merge block12 (treeBlock_merge block16 block20))) (treeBlock_merge (treeBlock_merge block24 (treeBlock_merge block28 block32)) (treeBlock_merge (treeBlock_merge block36 block40) (treeBlock_merge block44 block48)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block52 (treeBlock_merge block56 block60)) (treeBlock_merge (treeBlock_merge block64 block68) (treeBlock_merge block72 block76))) (treeBlock_merge (treeBlock_merge block80 (treeBlock_merge block84 block88)) (treeBlock_merge (treeBlock_merge block92 block96) (treeBlock_merge block100 block104))))) (treeBlock_merge (treeBlock_merge (treeBlock_merge (treeBlock_merge block108 (treeBlock_merge block112 block116)) (treeBlock_merge block120 (treeBlock_merge block124 block128))) (treeBlock_merge (treeBlock_merge block132 (treeBlock_merge block136 block140)) (treeBlock_merge (treeBlock_merge block144 block148) (treeBlock_merge block152 block156)))) (treeBlock_merge (treeBlock_merge (treeBlock_merge block160 (treeBlock_merge block164 block168)) (treeBlock_merge (treeBlock_merge block172 block176) (treeBlock_merge block180 block184))) (treeBlock_merge (treeBlock_merge block188 (treeBlock_merge block192 block196)) (treeBlock_merge (treeBlock_merge block200 block204) (treeBlock_merge block208 block212))))))
end p17bdee0k7

namespace p1ffffe0k8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ffffe0, goal := 0x931860, stock := [0x3e0,0x7c00,0xf8000,0x108420,0x210840,0x421080,0x842100,0x1084200,0x1f00000], fuel := 8
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x781412050b05c2a170985c0e170b0502a140a84426110c0402410070301a0c040301e0b0502c120b0b0181c06038182a05068140e05,24), pos := 0x3f00000000003c000000ce000031f8c3000700f000000fc0c0003f, neg := 0x33a024486850001602260029118004800180885100000c92440249 }
def cuts : List Bound := [pf7bde0k7.c.fact,p17bdee0k7.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p17bdee0k7.claim) pf7bde0k7.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ffffe0k8

namespace p1ffffffk9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def c : Cert := {
  mask := 0x1ffffff, goal := 0x931862, stock := [0x1f,0x3e0,0x7c00,0xf8000,0x108421,0x210842,0x421084,0x842108,0x1084210,0x1f00000], fuel := 9
  witnesses := [], count := 0
  forest := fun i => decodeNode 1 2 0x0 i
  links := linkRows #[[]]
  sample := (0x98443010090400010070301a0c04030080c0782c140b0482c060b0b0181c06038180806010182a05068140e05020141201018040001,24), pos := 0x8f000070ff87000078f000000ff000000ff8000007, neg := 0x400840c9250c261022000a9000004010c001a080000c442002221411118b }
def cuts : List Bound := [pf03defk8.c.fact,p1ffffe0k8.c.fact]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem known : Known cuts := (extendKnown (extendKnown noKnown p1ffffe0k8.claim) pf03defk8.claim)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem claim : Lower c.mask c.stock c.goal (c.fuel+1) :=
  certified c cuts known (by decide +kernel) (by decide +kernel) (by rfl)
end p1ffffffk9


def inputWords : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def targetWord : BitVec 25 := 9640034
def rowIndex (k : Fin 25) : Fin 5 := ⟨k.val / 5, by omega⟩
def columnIndex (k : Fin 25) : Fin 5 := ⟨k.val % 5, Nat.mod_lt _ (by decide)⟩

theorem inputProfile : ∀ k : Fin 25, inputWords.map (fun v => v.getLsbD k.val) =
    PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k) := by decide +kernel

theorem targetProfile : ∀ k : Fin 25, targetWord.getLsbD k.val =
    Nat.testBit 9640034 (5 * (rowIndex k).val + (columnIndex k).val) := by decide +kernel

theorem transfer (cert : Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 10)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (rep : PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640034 (5 * i.val + j.val)) C) :
    10 ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds inputWords C.gates fan
  let eb := C.gates.foldl hcsStep inputWords
  have same : eb.getD C.output 0 = targetWord := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let k : Fin 25 := ⟨j, hj⟩
    have hbank := inputProfile k
    have hfg := targetProfile k
    have hbits := hcsFoldBits inputWords k C.gates fan
    have hevj := rep (rowIndex k) (columnIndex k)
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun z => w.getD z false)])
      (PEqualNP.Represents.oneEach (rowIndex k) (columnIndex k))).getD C.output false =
      Nat.testBit 9640034 (5 * (rowIndex k).val + (columnIndex k).val) at hevj
    rw [← hbank, ← hbits] at hevj
    change (eb.getD C.output 0).getLsbD k.val = targetWord.getLsbD k.val
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 25) (vs ++ inputWords.map BitVec.toNat) targetWord.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := cert vs built av
  change 10 ≤ C.gates.length
  omega

theorem wordLower : Lower (fullMask 25) (inputWords.map BitVec.toNat) targetWord.toNat 10 := by
  have h : Lower (fullMask 25) p1ffffffk9.c.stock targetWord.toNat 10 :=
    hcsLowerEq (by decide +kernel) rfl (by decide +kernel) p1ffffffk9.claim
  apply lowerWeaken h
  have inc : (inputWords.map BitVec.toNat).all (fun w => decide (w ∈ p1ffffffk9.c.stock)) = true :=
    by decide +kernel
  intro w hw
  exact Or.inr (Or.inr (of_decide_eq_true ((List.all_eq_true.mp inc) w hw)))


end PEqualNP.Outside.V_meta_123606__k10.Certificates
namespace PEqualNP.Outside.V_meta_123606__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit where
  gates := [⟨.or, [4, 1]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [12, 18]⟩]
  output := 19

theorem witnessLegal : FanInTwo witness := by
  intro z hz
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem readsBack : NestedCover.ReadsBack 10 witness := by
  intro k hk a ha
  change k < 10 at hk
  interval_cases k <;> simp [witness, NestedCover.gateAt] at ha ⊢ <;> omega

theorem witnessSize : witness.size = 10 := by rfl

set_option maxRecDepth 8000 in
theorem computes : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640034 (5 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.V_meta_123606__k10

open PEqualNP.Outside.V_meta_123606__k10

theorem PEqualNP.Outside.V_meta_123606__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640034 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640034 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨⟨witness, witnessLegal, readsBack, witnessSize.le, computes⟩, ?_⟩
  intro C fan _ rep
  exact PEqualNP.Outside.V_meta_123606__k10.Certificates.transfer PEqualNP.Outside.V_meta_123606__k10.Certificates.wordLower C fan rep
